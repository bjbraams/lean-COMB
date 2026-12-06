# SymbolicMethodAndCombinatorialClasses: working notes

Draft of the SymbolicMethodAndCombinatorialClasses roadmap of `ROADMAP_PLANS.md` §2. Not
submitted; not part of the roadmap. `Suggested.lean` compiles against the pinned Mathlib
(fc4f59e5) and Tau Ceti (d91980bd) with
`lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false` and only `declaration uses
'sorry'` warnings (30 of them, one per Lean-named headline).

## GAPS entry → README target

- 4.2 rest: 2.1 `PowerSeries.exists_mul_mk_eq_iff` ((i) ⇔ (ii) over every nontrivial commutative
  ring, `Q(0) = 1`); 2.1 quotient form over a field (prose); 2.2 (iii) over a field of
  characteristic 0 (prose, Tau Ceti closed form); 2.3 polynomial case
  `PowerSeries.exists_eq_eval_iff`, `PowerSeries.eval_one_eq_factorial_mul_leadingCoeff`.
  The case `ℂ` stays with ClassicalArithmeticCompletion 2.59.
- 4.3: 1.1 `Finset.sum_subset_eq_iff`, `Finset.sum_superset_eq_iff`; 1.2 `sum_choose_eq_iff`,
  `egf_mul_egf`, EGF form (prose); 1.3 derangements (prose, via PoissonApproximation 4.2).
- 4.4 rest: 1.4 `IncidenceAlgebra.sum_Iic_eq_iff` (no bottom element), dual form (prose);
  1.5 `DivisorPoset`, `DivisorPoset.mu_apply`, arithmetic inversion (prose). Partition and boolean
  lattices stay with MobiusFunctionsOfLattices.
- 4.5 compositional form: 4.5 (prose corollary of #3561 1.1).
- 4.6: Layer 4 (`LabelledClass` with sum, product, `seq`, `set`, `cyc`; `count_set` against
  `blockProductSum`; `SET_k`, `CYC_k`, `exp A` as prose).
- 4.7: Layer 3 (`CombinatorialClass` with `seq`, `mset`, `pset`, `sym2`, `cyc`; dilation sums;
  necklace count `card_cycle_length_mul` by Burnside).
- 15.2 rest: 6.1 `card_triangulations`, 6.2 `card_avoids_231` (with general
  `Equiv.Perm.ContainsPattern`; the other three patterns of length 3 as prose), 6.3
  `standardCount_rect_two`.
- 15.3 Narayana: 6.4 `card_dyckWord_numPeaks`, `narayana_genFun`; sum and symmetry as prose.
  The ballot theorem stays with RandomWalkFluctuationTheory 1.3.
- 15.7: 5.1 tree classes, 5.2 `ogf_rootedTrees` (exp form), 5.3
  `count_rootedTrees_add_count_edgeRootedTrees` (dissymmetry), 5.4 `two_mul_ogf_freeTrees`
  (Otter). Product form and the agreement with Butcher trees are prose (RK 2.3).

Counts: 6 layers, 30 Lean-named headlines (30 `sorry`), 14 prose targets; 39 owned definitions
excluding the three local copies (`egf`, `blockProductSum`, `LinearRecurrence.ofMonic`) and the
helpers `DivisorPoset.ofPNat`, `DivisorPoset.divisors` (with the proved `le_def`,
`mem_divisors`).

## Decisions

- Finiteness is a predicate (`FiniteSizes`), not a structure field, so that every construction is
  a sorry-free definition; each transfer theorem assumes it of its inputs and concludes it of its
  outputs. Counts are `Nat.card`, so an infinite size class has count `0` (Check in 3.1).
- Unlabelled series are over any semiring/commutative ring; exp/log forms over a commutative
  `ℚ`-algebra; the MSET product form over a field (inverses), the PSET product over a
  `ℚ`-algebra; both with `[TopologicalSpace] [T2Space]` because Mathlib's
  `Nat.Partition.hasProd_genFun` needs `T2Space` (carry the supplier hypothesis).
- The Pólya exponents and the cycle exponent are one definition, `PowerSeries.dilationSum w f`,
  written by coefficients (no `tsum`, no topology needed); constant coefficient 0 by definition.
- Labelled classes are `obj : ℕ → Type*` on `Fin n`; the product relabels by increasing
  bijection implicitly (only sizes of label sets enter).
- `SET(A)` is Lean-named only through `count_set` (= block-product sum); its EGF `exp A` is a
  one-step composition with #3561 1.1, so prose (lesson: no restating owned targets).
- Derangement identities and the EGF form of binomial inversion are prose corollaries: #3561 2.3
  already contains the derangement EGF in another form, and PoissonApproximation 4.2 (main) counts
  permutations by fixed points. Route rests on PA 4.2 + `egf_mul_egf`, both at hand.
- `narayana` is defined with `narayana 0 0 = 1`, `narayana n 0 = 0` (n ≥ 1) to avoid the junk of
  the bare quotient (lean-COMB's `narayana 0 0 = 0`, and truncated `k − 1` gives `1` at `(1, 0)`);
  so `card_dyckWord_numPeaks` holds for all `n, k` with no hypotheses.
- 2.1 carries `[Nontrivial R]` (zero ring counterexample, Check) and `Q.coeff 0 = 1`, stated with
  `degree` (not `natDegree`) so that `Q = 1` works (`P = 0`).
- Tree classes use `Quot` of relations (no equivalence proofs needed in definitions); four classes
  (rooted, free, edge-rooted, arc-rooted) so that the dissymmetry theorem has standing and Otter's
  formula follows from it with 3.1 and 3.4.
- `ContainsPattern` is general (order embeddings), with `231 = finRotate 3`.
- `LinearRecurrence.ofMonic` is a local copy of the definition written in CAC 2.27's README
  (CAC's Suggested.lean has no declaration of it); docstring says so.

## Ownership evidence

- CAC 2.59 (main): Stanley 4.1.1 over `ℂ` (i)–(iii); 2.27 `ofMonic`; 2.39 Eulerian/Worpitzky.
- #3561 1.1 `exponential_formula` (k-block form and `egf (blockProductSum c) = exp C`, `c 0 = 0`);
  2.3 `egf_card_perm_cycle_lengths` (derangement case = Check there); Scope there: unlabelled
  enumeration, Pólya cycle index and species not treated.
- #3906: Layer 1 Example boolean μ, 1.2 products, 4.1 partition lattice; no divisor lattice.
- #3904 4.1 `wordSeries_freeHull_mul` (words); it says CombinatoricsOfWords owns the necklace
  count, but CombinatoricsOfWords (main) leaves the count of all necklaces out of scope.
- #3453: Gessel–Reutenauer Lyndon multisets (border only).
- RK 2.3 (main): `ButcherTree.treeCount`, values θ₁..θ₁₀, product form mod `x^N` over ℚ.
- BGW 2.6 (main): `card_planeTree_size`; RWFT 1.3 (main): ballot theorem.
- PoissonApproximation 4.2 (main): `card_filter_card_fixedPoints_eq`.
- ArithmeticDynamics 3.15 (main): primitive binary necklaces up to complement.
- AlgebraicTopologyPartII 3.1–3.3 (main): Witt–Euler exponents, Euler products over ℤ.
- Tau Ceti at pin: `IncidenceAlgebra.sum_Iic_sum_Iic_mu_mul`,
  `LinearRecurrence.isSolution_iff_exists_eq_sum_eval_mul_pow`, `PowerSeries.logOf_*`,
  `TauCeti.standardCount_mul_prod_hookLength`, `YoungDiagram.rect`,
  `TauCeti.NoncrossingPartition.card_fin_mul_card_parts_eq`. No narayana definition, no Dyck
  peaks, no classes.
- Locators were checked in the text dumps of the PDFs in References/ (printed page = PDF − 14
  for EC1 and Flajolet–Sedgewick). EC1 Prop 3.7.2 is on p. 265 (3.7.1 on p. 264); Example 3.8.4
  gives `μ(r, s) = μ(s/r)` on p. 268. Aigner (12) and the derangement EGF are on p. 64.
  Bergeron–Labelle–Leroux §4.1: (3) p. 278, (5) and the series p. 279, Theorem 1 (7) p. 280.
  Flajolet–Sedgewick: MSET/PSET/CYC proofs pp. 28–30 under Theorem I.1 (p. 27); CYC proof
  deferred to Appendix A.4 (p. 729).

## Numerical checks

Scripts and outputs in `notes/`:
- `checks_layers_1_2.py` / `.out`: subset and binomial inversion, egf product, derangements,
  divisor-poset μ (all `m, n ≤ 60`), chain μ, Fibonacci, polynomial case (Eulerian numerators,
  `P(1) = d! lead`), negative controls.
- `checks_layers_3_4.py` / `.out`: brute-force enumeration of SEQ/MSET/PSET/MSET₂/CYC and of
  labelled SEQ/SET/CYC/product against the series; dilation sums; necklaces for `k = 0, …, 3`.
- `checks_layers_5_6.py` / `.out`: trees through `n = 7` by Prüfer codes and canonical forms
  (rooted, free, edge-, arc-rooted; dissymmetry; Otter), Pólya recursion to 14; triangulations to
  `N = 10`; pattern avoidance to `n = 7`; SYT by hooks and brute force; Narayana by enumeration
  to `n = 7`; the quadratic for the Narayana series through `x⁹`.

## For the PR description

- Depends on: #3561 (ExponentialFormulaAndLabelledStructures: verbatim `egf`, `blockProductSum`;
  1.1 for 4.3 and 4.5). ROADMAP_PLANS §3 also lists #3906; no route here consumes it
  (MobiusFunctionsOfLattices is named in Scope as a nearby owner only).
- Related Tau Ceti work after the pin (origin/main 6231a9d8, per survey-A):
  `TauCeti/RingTheory/PowerSeries/EulerTransform.lean` (`subst_exp_eq_map_of_hasProd`: exp of
  `∑ N_n Xⁿ/n` equals the Euler product when `N_n = ∑_{d∣n} d e_d`, over ℤ; the integer form of
  the MSET translation of 3.3 and 5.2); `TauCeti/Combinatorics/Words/Necklace.lean` and
  `TauCeti/Combinatorics/Words/Lyndon/Count.lean` (Lyndon/necklace counts; compare 3.5);
  `TauCeti/Combinatorics/Tree/Plane.lean` (`TauCeti.PlaneTree`). Nothing post-pin for the divisor
  lattice, Narayana by peaks, pattern avoidance, triangulations or Otter.
- Prior formalization: lean-COMB at 8341dcc (cited in the README by module path, plain text).
- Necklace ownership: TransferMatrixMethod (#3904) says in its Scope that CombinatoricsOfWords
  owns the count of necklaces, but CombinatoricsOfWords (main) lists the count of all necklaces
  as not treated. 3.5 here owns that count; TransferMatrixMethod 4.3–4.4 (conjugates and cyclic
  shifts of very pure submonoids) is named as a nearby owner.

## Open questions

- Open question for the owner: keep 2.1 as a generalization or reduce it to prose. (2.1 contains
  CAC 2.59 (i) ⇔ (ii) as its case `R = ℂ`; the Scope now says so plainly, names CAC 2.26, and
  states that CAC owns the `ℂ` case with (iii).)
- 5.2 Pólya's equation in exp form vs RK 2.3's product form for Butcher trees: kept Lean-named
  because the objects differ (graph isomorphism classes) and Otter/dissymmetry need them.

## Pre-review round 1

All 13 findings were verified and all hold; none rejected.
- F01 (P1): the Check `(1 + x)/(1 − 2x)` was false (f(1) − 2f(0) = 1). Replaced by
  `(1 + x)/(1 − 2x − x²)` = 1, 3, 7, 17, 41 (EC1 Example 4.1.3, pp. 466–467, checked) and
  `1/(1 − 2x)`; `(1 + x)/(1 − 2x)` kept as a negative control for `deg P < deg Q`.
- F02: coordinator decision applied (2.1 stays Lean-named; Scope states the `ℂ` case is CAC 2.59
  (i) ⇔ (ii), owned there with (iii); CAC 2.26 in Needs and Scope). 2.3 no longer lists 2.1.
- F03: dissymmetry route corrected (edges oriented away from the centre; BLL p. 280 second case).
- F04: EC2 cited as the 2nd edition, Cambridge Studies in Advanced Mathematics 208, 2024
  (series number read from the front matter of the copy in References/).
- F05: `OrderBot DivisorPoset` (⊥ = 1) added; `LocallyFiniteOrderBot` is then inferred. The
  arithmetic inversion corollary now cites Mathlib's `moebius_inversion_bot`.
- F06: TransferMatrixMethod 4.3–4.4 named in Scope; discrepancy recorded for the PR description.
- F07: `Q = 2 − x` negative control added (computed in checks_layers_1_2.out).
- F08: nonvanishing of `P(1)` moved to a separate prose bullet "Exact degree" (iff form).
- F09: `(A + B)(x) = A(x) + B(x)` added to 4.1.
- F10: `hasProd_ogf_mset` over a commutative semiring with `T2Space`, factor written with
  `Nat.multichoose`; PSET split into `hasProd_ogf_pset` (commutative semiring) and `ogf_pset`
  (`ℚ`-algebra). New Check of the multichoose factor and of the product for counts 0, 1, 2, 1.
- F11: `atom` uses `PUnit`.
- F12: `IncidenceAlgebra.sum_Icc_mu_left`, `PowerSeries.logOf_eq_mk_iff`,
  `PowerSeries.logOf_one_sub_C_mul_X`, `PowerSeries.HasSubst.X_pow` named in Needs, contracts
  and `#check`.
- F13: Summary wording "without assuming a bottom element".
