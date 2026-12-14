# Pre-review 2: SymbolicMethodAndCombinatorialClasses (independent, bot format)

## Verdict

CHANGES NEEDED (one P2, in a prose route; the rest are small corrections)

## Summary

`Suggested.lean` compiles at the pins (Mathlib `1b1ccf4`, Tau Ceti `2fd255d`) with
`autoImplicit false`. There are 30 `sorry` warnings and nothing else. I tested all 30 Lean-named
headlines at small and degenerate cases and found no false statement. I recomputed every number
in the Checks that I sampled (list below) and read every source locator in the PDFs; all are
correct.

All 4 F, 7 C and 5 N items of the first pre-review are fixed in the head, except N05, which was
optional and left as it was. The checks behind this are listed at the end.

What the first round missed:
- the route of one prose corollary (1.5) rests on a Mathlib lemma that proves only one direction
  of the stated iff;
- one route step in 4.4 has no owner;
- several Mathlib lemmas at the pin that state route steps of 1.2 and 2.3, and Mathlib's
  `PowerSeries.expand`, are not named;
- a few wording slips.

## Findings

### F01 (P2): the route of arithmetic Möbius inversion (1.5) proves only one direction

README 1.5, third bullet (README lines 189–195): the iff "`g(n) = ∑_{d ∣ n} f(d)` for all `n` if
and only if `f(n) = ∑_{d ∣ n} μ(n/d) g(d)` for all `n`" is said to follow "by
`DivisorPoset.mu_apply` and Mathlib's `IncidenceAlgebra.moebius_inversion_bot` (the divisor poset
has the bottom element `1`, so the generality of 1.4 is not needed here)".

At the pin, `IncidenceAlgebra.moebius_inversion_bot` proves only one direction. Its `#check`
output from the compile run:
`(∀ x, g x = ∑ y ≤ x, f y) → ∀ x, f x = ∑ y ≤ x, μ y x * g y`. So the converse has no step in
the route.

The module docstring disagrees with the README. Its prose-target list (Suggested.lean line 48)
gives the route as "`DivisorPoset.mu_apply` with `IncidenceAlgebra.sum_Iic_eq_iff`", which is
complete. The same imprecision is in 1.4, README line 164: "Mathlib's
`IncidenceAlgebra.moebius_inversion_bot` is the case with a bottom element". It is only the
forward implication of that case.

1.4 does apply to the divisor poset. In a scratch copy, `#synth LocallyFiniteOrderBot
DivisorPoset` finds `LocallyFiniteOrder.toLocallyFiniteOrderBot`, and
`Finset.Iic n = DivisorPoset.divisors n` follows by `ext; simp [DivisorPoset.mem_divisors]`.

Fix:
- In 1.5, route the iff through 1.4's `IncidenceAlgebra.sum_Iic_eq_iff` with
  `DivisorPoset.mu_apply` and `DivisorPoset.mem_divisors`, as the docstring does. Alternatively,
  use `moebius_inversion_bot` for (⇒) and Tau Ceti's `IncidenceAlgebra.sum_Iic_sum_Iic_mu_mul`
  for (⇐).
- Delete "so the generality of 1.4 is not needed here".
- Add 1.4 (or the Tau Ceti lemma) to the 1.5 *Needs:* line.
- In 1.4, write "is the forward implication in the case with a bottom element".

## Small corrections

- **C01.** The 4.4 route has a step with no owner. Both the route of `egf_cyc` and the CYCₖ
  corollary use "a partition into `k` blocks carries `(k − 1)!` cyclic orders". The definition
  `LabelledClass.cyc` writes a cyclic order as `σ : Equiv.Perm π.parts` with
  `σ.IsCycleOn Set.univ`. No supplier, Mathlib lemma or target counts these permutations.
  Mathlib at the pin has `Equiv.Perm.card_of_cycleType` (`GroupTheory/Perm/Centralizer.lean`;
  apply it with `m = {k}` for `k ≥ 2`). For `k = 1` the identity is the only cyclic order; its
  cycle type is `0`, not `{1}`, so this case is separate. The step from `IsCycleOn Set.univ` to
  cycle type `{k}` needs `Equiv.Perm.IsCycle.isCycleOn` and a support argument.
  `Equiv.Perm.card_of_cycleType_singleton`, which ExponentialFormulaAndLabelledStructures 2.3
  cites, does not exist at Mathlib `1b1ccf4`.

  Fix: name `Equiv.Perm.card_of_cycleType` in the 4.4 *Needs:* line, the Mathlib contract and
  the `#check` block, and add the `k = 1` case and the `IsCycleOn` bridge to the route.
- **C02.** Mathlib at the pin states several route steps of 2.3 and 1.2, and the README names
  none of them. All are in `Mathlib/Algebra/Group/ForwardDiff.lean`:
  - `shift_eq_sum_fwdDiff_iter` (Gregory–Newton) is the Newton series
    `f(n) = ∑_j C(n, j) Δ^j f(0)` in the 2.3 route. It also gives (⇐) of binomial inversion
    directly, with `a(k) = Δ^k b(0)` via `fwdDiff_iter_eq_sum_shift`.
  - `Polynomial.fwdDiff_iter_eq_zero_of_degree_lt` is "the first implies the third since `Δ`
    lowers degree" (2.3).
  - `Polynomial.fwdDiff_iter_degree_eq_factorial` (`Δ^{deg p} p = lead p · (deg p)!`) gives
    `eval_one_eq_factorial_mul_leadingCoeff` in a few lines. `P(1)` is the sum of the
    coefficients of `P` up to `x^d`, which is the coefficient of `x^d` in `(1 − x)^d ∑ p(n)xⁿ`,
    which is `Δ^d p(0)`. This is shorter than the basis `C(n + d − j, d)` route.

  Fix: name them on the 1.2 and 2.3 *Needs:* lines, in the contract and in the `#check` block,
  and use them in the routes (defer to Mathlib).
- **C03.** Mathlib at the pin has `PowerSeries.expand p hp : R⟦X⟧ →ₐ[R] R⟦X⟧`
  (`Mathlib/RingTheory/PowerSeries/Expand.lean`), the substitution `x ↦ x^p`. The README writes
  `f(x^k)` in three ways: as `.subst (X ^ 2)` in `two_mul_ogf_sym2` and `two_mul_ogf_freeTrees`,
  by coefficients in `dilationSum`, and by coefficients in the factor of `hasProd_ogf_mset`. Tau
  Ceti at the pin has `PowerSeries.hasProd_expand` and `PowerSeries.coeff_tprod_expand`
  (`TauCeti/RingTheory/PowerSeries/Expand.lean`), the convergence of products of factors
  `f_c(x^{m_c})`, which is the shape of the product forms of 3.3.

  Fix: either use `expand` in these statements, or say once in the Conventions (Dilations) that
  `f(x^k)` is Mathlib's `PowerSeries.expand k`, and that `.subst (X ^ 2)` and the coefficient
  forms agree with it. Name the Tau Ceti lemmas as possible route tools for 3.3.
- **C04.** Locator for the necklace count (3.5): Flajolet–Sedgewick, Theorem I.1, p. 27, "for the
  class of `k` atoms", is a specialization the reader has to carry out. The book states the count
  directly in (64)–(65), p. 64: `N_n = (1/n) ∑_{k ∣ n} φ(k) 2^{n/k}`, with "replacing 2 by m" for
  an `m`-ary alphabet on the same page (PDF page 78). Cite (64)–(65), p. 64, and add it to the
  References entry.
- **C05.** `LabelledClass.count`, `LabelledClass.FiniteSizes` and `LabelledClass.egf` have no
  Check that names them, and no negative control. The unlabelled side has one: an infinite size
  class has `count = 0` (3.1). Add, for example:
  - `Z.egf = x`;
  - `U.egf = eˣ − 1`;
  - a class with infinitely many objects on `Fin 1` has `count 1 = 0` and is not `FiniteSizes`.
- **C06.** Conventions, Narayana numbers: "`C(n, k) C(n, k − 1)/n` for `k ≥ 1`" divides by `0`
  at `n = 0`. The Lean definition gives `narayana 0 k = 0` for `k ≥ 1` (since `C(0, k) = 0` and
  `0 / 0 = 0` in `ℕ`). That is the right count (no Dyck word of semilength `0` has a peak), but
  the README does not say it. Write "for `n, k ≥ 1`, with `narayana 0 k = 0` for `k ≥ 1`". Make
  the same change in the docstring of `narayana`.

## Format notes

- **N01.** In the module docstring, Suggested.lean lines 42–44, the 1.3 item ends "(the series
  `(1 - x) D(x) = e^{-x}` is only a Check there, …)". Here "there" reads as PoissonApproximation
  4.2. The series is a Check of 1.3 in this roadmap (README 1.3). Write "only a Check of 1.3 here".
- **N02.** The docstring of `eval_one_eq_factorial_mul_leadingCoeff` adds "which is nonzero when
  `p ≠ 0`". That is not a conjunct, and the README does not attach it to the bullet. Drop it, or
  move it to the exact-degree prose corollary, where it belongs (it uses `CharZero`).
- **N03.** body.md, "Named in Scope as nearby owners": the list omits ClassicalArithmeticCompletion
  2.39 (Eulerian numbers and Worpitzky's identity), which the README Scope names. Add it.
- **N04.** body.md counts: "42 owned definitions and structures". This is correct, but it leaves
  out the 5 instances on `DivisorPoset`. Adding "and 5 instances" stops a reader from recounting
  45 + 5 against 42.
- **N05.** The README 1.4 *Needs:* line lists `IncidenceAlgebra.moebius_inversion_bot`, which the
  1.4 route does not use; it appears only in a remark. After F01 it belongs on the 1.5 line, if
  anywhere.

## Questions

None beyond the owner question on the generality of 2.1 (nontrivial commutative ring against the
plan's "every field"). That one is carried from round 1 and is not a finding.

## Source issues

None. Every locator checked is correct; see below.

## Check of the first-round items against the head

- **F01** (sign in the 2.3 route): fixed. README 2.3 now reads "is `Δ^{d+1} f(n)`".
- **F02** (Summary hypotheses): fixed. The Summary says "over every nontrivial commutative ring"
  and "with `P(1) = d! · lead f` when `f` has degree exactly `d`". The sum and product rules and
  `MSET₂` are no longer under "no object of size `0`".
- **F03** (4.4 *Needs:*): fixed. The line now reads: ExponentialFormulaAndLabelledStructures 1.1
  (the `k`-block form); `PowerSeries.logOf_eq`, `coeff_log`, `coeff_subst'`; 4.3. These are
  `#check`ed and exist at the pin. The Layer 4 Dependencies line, the contracts and body.md agree
  with it. The `(k − 1)!` step is still unowned; see C01.
- **F04** (derangement series): fixed by demotion to a Check of 1.3 that names the owner in prose.
  It is gone from the prose-target lists in the README and the docstring. The docstring wording
  slip is N01.
- **C01–C07**: fixed:
  - the 2.26 wording; 2.26 off the 2.1 *Needs:* line;
  - the central-edge clause, matching BLL p. 280, 1st case;
  - the normalization of Stanley EC2 5.1.4, matching p. 3;
  - Checks split, with negative controls for every definition named in round 1;
  - 1.4 Checks split;
  - `YoungDiagram.rect` justified, with the `ofRowLens` Check;
  - the layer-independence sentence.
- **N01–N04**: fixed:
  - no doubled bullet spaces;
  - SETₖ etc. outside code spans;
  - `moebius_inversion_top` and `logOf_eq_mk_iff` gone;
  - MarkovRandomFieldsAndAutoModels 2.1 named and linked; AnalyticCombinatoricsSingularityAnalysis
    named in prose.
- **N05**: left as it was (optional).

## What was checked

- **Compilation.** `scratch_comb/compile.sh` on a copy of `Suggested.lean`
  (`scratch_comb/work/prereview/SymbolicMethodAndCombinatorialClasses/round2/S.lean`,
  autoImplicit off) gives 30 `sorry` warnings at the 30 headline lines, with no errors and no
  other warnings. A second copy (`T.lean`) did the following:
  - printed `card_dyckWord_numPeaks`, `eval_one_eq_factorial_mul_leadingCoeff`, `ogf_cyc` and
    `narayana_genFun` with `pp.numericTypes true`. No ℕ-defaulted binders, no absorbed trailing
    terms, and `k - (1 : ℕ)` is guarded by `1 ≤ k`;
  - ran `#synth LocallyFiniteOrderBot DivisorPoset`;
  - proved `Iic n = divisors n`.
- **Statements at small cases** (by hand and in `round2/chk.py`):
  - 2.1: `Q = 1`, the zero ring, `Q = 1 + x`; the `ofMonic` coefficient convention against
    Mathlib's `IsSolution`.
  - 2.3: `p = 0`, constant `p`, `3n² − n + 5`; char 2 as a reason for `CharZero`.
  - `two_mul_ogf_sym2` in characteristic 2 (Frobenius).
  - `card_cycle_length_mul` at `n = 0`, `k = 0`, and `(k, n) = (2, 3)`.
  - The `subst` and `logOf` arguments of `ogf_mset`, `ogf_pset`, `ogf_cyc` and `egf_cyc`: constant
    coefficient `0` or `1`, so no junk.
  - `LabelledClass.seq`, `set` and `cyc` at `n = 0, 1` and for `A = 1 + Z`.
  - The tree classes at `n = 0, 1, 2`.
  - `Polygon` at `N = 2, 3`.
  - `ContainsPattern` for `k > n`.
  - `standardCount_rect_two` at `n = 0`.
  - `narayana` at `(0, k)`, `(1, 0)` and `k > n`.
- **Numbers recomputed** (`round2/chk.py`, `python3 -I`):
  - 1.1: `23` against `−23`, and the superset form on all subsets.
  - 1.2: the unsigned control `3ⁿ`.
  - 1.3: `D_0..D_9` and the `1, 2, 5, 16, 65` control.
  - 2.1: Pell `1, 3, 7, 17, 41`, `(1 + x)/(1 − 2x)`, `(1 + x²)/(1 − x − x²)`.
  - 2.3: the Eulerian numerators for `r ≤ 4`, `5 − 8x + 9x²`, `x²`, and the `2ⁿ` control.
  - 3.4: the `MSET₂` counts.
  - 3.5: binary, ternary and `CYC(one each)` counts, and the `10/3` and `18` controls.
  - 4.1–4.4: `(eˣ − 1)²`, Fubini, `CYC(U)`, Bell.
  - Layer 5: `T` and `t` through `n = 14` (both match BLL p. 279); arc-rooted and edge-rooted
    counts through 7; dissymmetry sums; the `1/2` control.
  - 6.1: diagonals, triangulations and noncrossing sets for `N = 2..7`.
  - 6.2: consecutive `231` (16).
  - 6.4: peaks and valleys at `n = 4`.
- **Locators read in the PDFs** in `~/lean-COMB/References/`:
  - Flajolet–Sedgewick: Theorem I.1 p. 27; (73) p. 71; Note I.44 (76) p. 72; Theorem I.3 p. 84;
    Theorem II.1 pp. 103–104; (57) and Note VII.26 (59) pp. 481–482; and (64)–(65) p. 64 (C04).
  - Bergeron–Labelle–Leroux §4.1: (3b) p. 278; (5) and both series p. 279; Theorem 1 (7) and the
    two cases of the proof p. 280.
  - Stanley EC1: Theorem 2.1.1 p. 195, (2.8) p. 197, (2.9)–(2.10) and Example 2.2.1 pp. 198–199,
    Propositions 3.7.1–3.7.2 pp. 264–265, Example 3.8.4 pp. 267–268, Theorem 4.1.1 pp. 464–465
    (`d ≥ 1`, `α_d ≠ 0`, (i) the quotient, (ii) the recurrence), Example 4.1.3 pp. 466–467,
    Corollary 4.3.1 and its remark p. 472.
  - Stanley EC2: Proposition 5.1.1 pp. 1–2 and Theorem 5.1.4 p. 3.
  - Aigner: (12) and `D(z)` pp. 64–65, Theorems 5.1 and 5.3 pp. 184–185.
  - Graham–Knuth–Patashnik: (7.75) p. 366.
  - Kauers–Paule: Theorem 4.3 p. 74.
  - Stanley, *Catalan Numbers*: Theorem 1.5.1 p. 8, item 1 p. 15, item 116 p. 37 (312-avoiding)
    with the solution p. 79 (bijection to 231), item 168 p. 44, A46(a) pp. 124–125, A46(b) (4.16)
    p. 125 (`F = ∑_{n,k ≥ 1}`, which agrees with `G − 1`).
- **Owners.**
  - The open-PR list was refreshed through the API: 360 open PRs, searched by keyword. The only
    combinatorics PR opened since round 1 is #4331 ContinuumRandomTrees (plane trees and the CRT,
    no counts of unlabelled trees, no Catalan or Otter); it owns nothing here.
  - #3906 MobiusFunctionsOfLattices at `ffbd870`: products (1.2), chains, no divisor poset.
  - #3561 at `6386894` (still the head): `egf` and `blockProductSum` bodies are verbatim. Its 2.3
    route counts cyclic permutations with `Equiv.Perm.card_of_cycleType_singleton`, which is
    absent at the Mathlib pin (C01).
  - Main at `b29df74`: RungeKuttaOrderTheoryAndBSeries 2.3 (`θ_1..θ_10`, product form modulo
    `x^N` over `ℚ`), PoissonApproximation 4.2 and ClassicalArithmeticCompletion 2.27 match the
    contracts. The CAC `Suggested.lean` has no `ofMonic` declaration, so the local copy follows
    the README prose of 2.27, as the docstring says.
  - Tau Ceti at `2fd255d`:
    - no classes, necklaces, Dyck peaks or triangulations;
    - `NoncrossingPartition/Narayana.lean` has the Narayana quadratic only as private
      declarations, and publicly the counts used in the Checks of 6.4;
    - the hook-length and closed-form signatures match the contracts.
- **Post-pin names in body.md.** `YoungDiagram.rect` (`Young/Rect/Basic.lean`), `logOf_prod`
  (`Log/Basic.lean`), `subst_exp_eq_map_of_hasProd` (`EulerTransform.lean`),
  `sum_divisors_mul_card_isLyndon` and `PlaneTree` are absent at `2fd255d` and present on Tau
  Ceti `origin/main`, at the stated paths. The README mentions none of them.
- **Form.**
  - Lines ≤ 100 in both files.
  - No code span broken across lines.
  - Every Lean-like README code span occurs in `Suggested.lean`, qualified names counted within
    their namespaces.
  - README links target only roadmaps on main.
  - No status words or PR numbers in the README.
  - `metadata.toml` holds only `topic`.
  - body.md counts are exact: 30 headlines, 30 `sorry`, 2 helpers, 45 `def`/`structure`
    declarations of which 42 are owned and 3 are copies, and 5 instances. The depends-on list is
    #3561 only.

## Response to second pre-review

- **F01** fixed. 1.5 routes the iff through `IncidenceAlgebra.sum_Iic_eq_iff` of 1.4 with
  `DivisorPoset.mu_apply` and `DivisorPoset.mem_divisors`; "the generality of 1.4 is not needed"
  is gone; the 1.5 *Needs:* line has 1.4 in place of `moebius_inversion_bot`. 1.4 now says
  "the forward implication in the case with a bottom element"; the Mathlib contract says the same.
- **C01** fixed, with one correction to the finding: `Equiv.Perm.card_of_cycleType_singleton`
  does exist at Mathlib `1b1ccf4` (`GroupTheory/Perm/Centralizer.lean`, line 715:
  `#{g | g.cycleType = {n}} = (n - 1)! * choose (card α) n` for `2 ≤ n ≤ card α`); it is the
  direct tool and is used instead of the general `card_of_cycleType`. 4.4 has a route for the
  `(k − 1)!` step: `k = 1` separately; for `k ≥ 2` the bridge `IsCycleOn Set.univ` ⇔ cycle type
  `{k}` by `Equiv.Perm.isCycle_iff_exists_isCycleOn`, `Equiv.Perm.IsCycle.cycleType`,
  `Equiv.Perm.card_cycleType_eq_one`, `Equiv.Perm.sum_cycleType`. Named on the 4.4 *Needs:* line,
  in the Mathlib contract and `#check`ed.
- **C02** fixed. `shift_eq_sum_fwdDiff_iter`, `Polynomial.fwdDiff_iter_eq_zero_of_degree_lt` and
  `Polynomial.fwdDiff_iter_degree_eq_factorial` on the 1.2/2.3 *Needs:* lines, in the contract
  and `#check`ed; the (⇐) route of binomial inversion and the 2.3 route use them, and the `P(1)`
  route is now `P(1) = [x^d] (1 − x)^d ∑ p(n)xⁿ = Δ^d p(0) = d! · lead p` (checked on
  `3n² − n + 5`).
- **C03** fixed. Conventions (Dilations) say that `f(xᵏ)` is `PowerSeries.expand k`, equal to
  the substitution by `PowerSeries.expand_apply`, with coefficients by `PowerSeries.coeff_expand`,
  and that the forms in 3.3, 3.4, 5.4 agree with it. Tau Ceti `PowerSeries.hasProd_expand` and
  `PowerSeries.coeff_tprod_expand` are named as possible route tools for 3.3 (Needs, route,
  contract, Layer 3 Dependencies, `#check`; import `TauCeti.RingTheory.PowerSeries.Expand`, built
  into the overlay). The statements are unchanged.
- **C04** fixed. Read (64)–(65), p. 64 (PDF p. 78); 3.5 cites it, with the `m`-ary remark, and
  the References entry lists it.
- **C05** fixed. Checks `Z.count`, `Z.egf = x`, `U.egf = eˣ − 1`, and the negative control
  (infinitely many objects on `Fin 1`: `count 1 = 0`, not `FiniteSizes`) in 4.1.
- **C06** fixed in the Conventions and the `narayana` docstring.
- **N01**, **N02** fixed (N02: dropped from the docstring; the exact-degree corollary already
  carries the nonvanishing).
- **N03**, **N04** fixed in body.md.
- **N05** fixed with F01.
- Owner question (generality of 2.1) left as it is.

Numbers recomputed in `notes/checks_prereview2_fix.py`. `Suggested.lean` compiles at the pins
with 30 `sorry` warnings and nothing else; lines ≤ 100; every Lean-like README code span occurs
in `Suggested.lean`.
