# Import structure of the AxiomMath formalization of Stanley

The 23 directories under `EnumerativeCombinatorics/` in
[AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics)
are topic modules, and they import one another. They are not 23 independent
developments sitting only on `Definitions.lean`, `Characterizations.lean`, and
Mathlib. `Characterizations.lean` is not in their import graph at all.

This note records the tree of that repository at `main` (472 Lean files under
`EnumerativeCombinatorics/`). The labels below are the
`@[enumerative_combinatorics "…"]` attributes in those files. The project’s
`formalization.yaml` ties them to Volume 1, second edition (2012), Chapters 1–4,
and Volume 2, first edition (1999), Chapters 5–7 and the two appendices to
Chapter 7. Section numbers below follow that edition. The `COMB-bib.md` entry
for Volume 2 is the 2023 second edition, whose section numbers do not match
this formalization one-for-one.

## What the three root files are

### `Attr.lean`

* Imports `Lean` only.
* Imported by `Definitions.lean` and some topic files.
* Defines the `@[enumerative_combinatorics "…"]` tag.

### `Definitions.lean`

* Imports `Mathlib` and `Attr.lean`.
* Imported by 80 topic files directly, and by 463 of the 469 topic files once sibling imports are followed.
* One file, sectioned by Stanley’s chapters, holding the definitions in which the results are stated.

### `Characterizations.lean`

* Imports `Definitions.lean` only.
* Imported by the umbrella `EnumerativeCombinatorics.lean` only. None of the 23 directories import it.

`Characterizations.lean` restates some definitions as `↔` characterizations
(`Iff.rfl` or the same unfolding), because the challenge file states those
definitions that way. It is a leaf next to the proofs, not a common foundation.

The umbrella `EnumerativeCombinatorics.lean` does `public import` of every topic
file, plus `Definitions`, `Characterizations`, and `Attr`. That is the package
root. The topic files do not import the umbrella.

Every topic file reaches Mathlib. `Definitions.lean` imports the whole `Mathlib`
aggregate, and many files also import specific Mathlib modules. Six files never
reach `Definitions.lean`. They are Mathlib-only arguments for a single book
statement:

* `Counting/FiniteDifference.lean`
* `FiniteFieldMatrix/OrbitTypeCount.lean`
* `FiniteFieldMatrix/InjectiveLinearMapCount.lean` (Theorem 1.10.7)
* `InclusionExclusion/ShiftedSequenceCount.lean`
* `InclusionExclusion/ShiftedSequence.lean` (Theorem 2.4.4)
* `GLRepresentation/KroneckerEigenvalues.lean` (Volume 2, p. 446)

## Namespaces

The 23 directories are the module paths: `EnumerativeCombinatorics.Poset.Basic`,
`EnumerativeCombinatorics.SymmetricFunction.Schur.Pieri`, and so on. Inside the
files, the declarations sit in one namespace, `EnumerativeCombinatorics` (672
namespace declarations). A declaration is
`EnumerativeCombinatorics.lagrange_inversion`, not
`EnumerativeCombinatorics.PowerSeries.lagrange_inversion`. A few files add a
short auxiliary namespace for a local type (`FinDigraph`, `NCPowerSeries`,
`Arrangement`, `PlanePartition`, and similar). Those are not a namespace per
directory.

## Cross-imports

Of the 469 topic files, 186 import a module in another of the 23 directories.
Files also import their own directory heavily. Two directories import nothing
outside themselves: `Partition` and `RationalSeries`. Two are imported by
nobody else: `HyperplaneArrangement` and `Tree`. Everyone else has at least one
cross-edge.

Direct edges. The count is the number of files in the directory.

* `AlgebraicSeries` (18 files) imports `NoncommutativeSeries` and `RationalSeries`.
* `Counting` (7 files) imports `ExponentialFormula` and `Permutation`.
* `Digraph` (19 files) imports `Poset`, `PowerSeries`, and `RationalSeries`.
* `ExponentialFormula` (16 files) imports `Counting`, `IncidenceAlgebra`, `Polyhedral`, `Poset`, `PowerSeries`, and `SymmetricFunction`.
* `FiniteFieldMatrix` (10 files) imports `Partition`, `Permutation`, and `Poset`.
* `GLRepresentation` (36 files) imports `PlanePartition`, `SymmetricFunction`, and `SymmetricGroupCharacter`.
* `HyperplaneArrangement` (8 files) imports `IncidenceAlgebra` and `Poset`.
* `IncidenceAlgebra` (12 files) imports `Counting`, `FiniteFieldMatrix`, `InclusionExclusion`, `PPartition`, `Permutation`, and `Poset`.
* `InclusionExclusion` (10 files) imports `Counting`.
* `LatticePath` (7 files) imports `Counting` and `NoncommutativeSeries`.
* `NoncommutativeSeries` (14 files) imports `AlgebraicSeries`.
* `PPartition` (7 files) imports `Counting`, `Permutation`, `Poset`, `SymmetricFunction`, and `YoungTableau`.
* `Partition` (12 files) imports nothing outside itself.
* `Permutation` (23 files) imports `InclusionExclusion`, `Partition`, `PlanePartition`, `Poset`, `PowerSeries`, `SymmetricFunction`, and `YoungTableau`.
* `PlanePartition` (8 files) imports `Partition`, `SymmetricFunction`, and `YoungTableau`.
* `Polyhedral` (23 files) imports `IncidenceAlgebra`, `PPartition`, `Poset`, and `RationalSeries`.
* `Poset` (29 files) imports `Counting`, `FiniteFieldMatrix`, `IncidenceAlgebra`, `Permutation`, `PowerSeries`, and `YoungTableau`.
* `PowerSeries` (8 files) imports `Polyhedral` and `Poset`.
* `RationalSeries` (11 files) imports nothing outside itself.
* `SymmetricFunction` (90 files) imports `Counting`, `ExponentialFormula`, `FiniteFieldMatrix`, `LatticePath`, `PPartition`, `Partition`, `Permutation`, `PowerSeries`, `SymmetricGroupCharacter`, and `YoungTableau`.
* `SymmetricGroupCharacter` (18 files) imports `GLRepresentation`, `Partition`, `Permutation`, `SymmetricFunction`, and `YoungTableau`.
* `Tree` (19 files) imports `Counting`, `Digraph`, `NoncommutativeSeries`, and `PowerSeries`.
* `YoungTableau` (64 files) imports `PPartition`, `Partition`, `Permutation`, `Poset`, `SymmetricFunction`, and `SymmetricGroupCharacter`.

The thick mutual clusters are the poset group (`Poset`, `IncidenceAlgebra`,
`Permutation`, `PowerSeries`, `FiniteFieldMatrix`) and the symmetric-function
group (`SymmetricFunction`, `YoungTableau`, `SymmetricGroupCharacter`,
`PPartition`, `Permutation`). `AlgebraicSeries` and `NoncommutativeSeries`
import each other. `Counting` and `ExponentialFormula` import each other.
Because of those cycles, following import chains from most directories
eventually reaches most of the others. That is a property of the cycles, not a
sign that each file depends on every topic.

The per-result dependency graph is the one published at
<https://enumerativecombinatorics.axiommath.ai>.

## How the 23 directories meet the seven chapters

The split is by subject, and a subject often occupies one section, sometimes
two chapters. Counts are attribute tags in that directory, including auxiliary
lemmas. Definitions themselves are concentrated in `Definitions.lean` (about
620 definition tags across all chapters and both appendices).

**Chapter 1** (counting, statistics, the twelvefold way, matrices over a finite
field) is spread over four directories:

* `Permutation` — §§1.3–1.6 (descents, Eulerian numbers, pattern avoidance,
  increasing trees, secant and tangent numbers, the cd-index). 125 of its tags.
* `Counting` — §§1.2 and 1.9 (multisets, compositions, set partitions, the
  twelvefold way). 52 tags.
* `FiniteFieldMatrix` — §1.10 (subspaces, `GL(n,q)`, orbit types, cycle index).
  46 tags.
* `Partition` — §§1.7–1.8 (q-binomial coefficients, conjugates, Durfee square).
  41 tags.

**Chapter 2** (sieve methods) is mostly two directories, with one section
living elsewhere:

* `InclusionExclusion` — §§2.1–2.4 and 2.6 (inclusion-exclusion, rook
  polynomials, the ménage problem, sign-reversing involutions). All 46 tags.
* `LatticePath` — §2.7 (nonintersecting paths, Lindström–Gessel–Viennot). 14
  tags.
* `Partition` also carries §2.5 (unimodal sequences and V-partitions), 14 tags.

**Chapter 3** (posets) is five directories:

* `Poset` — §§3.1–3.8, 3.16–3.17, 3.20–3.21 (graded posets, lattices, Eulerian
  posets, the cd-index, promotion, differential posets). All 178 tags.
* `IncidenceAlgebra` — §§3.9 and 3.12–3.14, 3.18–3.19 (Möbius function,
  R-labelings, binomial posets, rank selection). All 110 tags.
* `HyperplaneArrangement` — §3.11. All 65 tags. Nothing else imports this
  directory.
* `PPartition` — §3.15, 39 tags, plus 11 tags from §7.19 (reverse
  `(P,ω)`-partitions and quasisymmetric functions).

**Chapter 4** (rational generating functions) is four directories:

* `Polyhedral` — §§4.5–4.6 (linear Diophantine equations, cones, magic squares,
  Ehrhart theory). All 145 tags.
* `RationalSeries` — §§4.1–4.4 (rational series, recurrences, quasipolynomials).
  All 45 tags. No imports outside itself.
* `Digraph` — §4.7 (transfer matrix, walks, free monoids), 34 tags, and also
  §5.6 below.

**Chapter 5** (trees, the exponential formula, Lagrange inversion) is four
directories, plus the second half of `Digraph`:

* `ExponentialFormula` — §§5.1–5.2 and 5.5. All 84 tags.
* `Tree` — §5.3 (planted forests, degree sequences), 53 tags, and §6.2 below.
  Nothing else imports this directory.
* `PowerSeries` — §5.4 (Lagrange inversion) and the series operations of §§5.1
  and 5.5, 37 tags, plus 7 tags from §1.1 (ordinary and exponential generating
  functions).
* `Digraph` — §5.6 (oriented trees, the matrix-tree theorem, the BEST theorem).
  76 tags.

**Chapter 6** (algebraic, D-finite, and noncommutative series) is three
directories, plus pieces of `Tree` and `LatticePath`:

* `AlgebraicSeries` — §§6.1, 6.3–6.4 (algebraic series, Puiseux series, the
  diagonal, D-finiteness). All 80 tags.
* `NoncommutativeSeries` — §§6.5–6.7. All 60 tags.
* `Tree` — §6.2 (plane trees, polygon dissections, Catalan numbers). 42 tags.
* `LatticePath` — a short piece of §6.3. 5 tags.

**Chapter 7** (symmetric functions), together with its two appendices, is six
directories:

* `SymmetricFunction` — the body of the chapter: bases, Cauchy identities,
  specializations, ω, the scalar product, plethysm, quasisymmetric functions,
  Pólya enumeration. 208 tags in Chapter 7, plus 22 from Appendix 2.
* `YoungTableau` — §§7.10–7.14 and 7.23 (RSK, Kostka numbers, jeu de taquin
  material that the chapter uses), 83 tags, and Appendix 1 (Knuth equivalence,
  jeu de taquin, the Littlewood–Richardson rule), 89 tags.
* `PlanePartition` — §§7.20–7.22 (plane partitions, the hook-content formula,
  MacMahon’s box formula). All 49 tags.
* `SymmetricGroupCharacter` — §§7.17–7.18 (Murnaghan–Nakayama, the
  characteristic map, irreducible characters), 46 tags, plus 13 from Appendix 2.
* `GLRepresentation` — Appendix 2 only (polynomial and rational representations
  of `GL(n)`, Schur–Weyl, characters of `SL(n)`). All 68 tags.
* `Permutation` and `PPartition` contribute the Chapter 7 sections already noted
  (§§7.7, 7.19, 7.23).

The seven chapters are not seven of these directories. Each chapter is a small
group of them, and several directories deliberately straddle two chapters
because Stanley uses the same objects in both: `Digraph` (4.7 and 5.6), `Tree`
(5.3 and 6.2), `PPartition` (3.15 and 7.19), `Partition` (1.7–1.8 and 2.5).

## A family of roadmaps

A family of 18 roadmaps fits the book. Each one is a Stanley subject large
enough to be its own roadmap, and small enough that its Axiom citation is one
directory, or one chapter-tagged half of a directory that Axiom itself split
across two chapters. Section numbers follow the edition the formalization uses:
Volume 1, second edition, and Volume 2, first edition.

### The cut

Three rules fix the list.

* A roadmap owns one vocabulary. Its Axiom citation is a directory prefix, not
  a scatter of files.
* An Axiom directory is split only where its own files already carry two
  Stanley chapter tags and the two halves have different consumers. That
  happens for `Digraph`, `Tree`, `Partition`, `PPartition`, `Permutation`,
  `LatticePath`, and `YoungTableau`.
* The dependency order is the order of the mathematics. An Axiom import cycle
  is not copied. Where two directories import each other, the earlier roadmap
  owns the definitions and the statements that use only earlier material, and
  the later roadmap owns the statements that need the new vocabulary.

`Definitions.lean` is the common definition source, cited by every roadmap.
`Characterizations.lean` has nothing to cite: no topic file imports it. Each
target, in the usual "Prior formalization" section, names a Stanley label (the
`@[enumerative_combinatorics "…"]` attribute) and the Axiom module that proves
it. The Axiom text is a source, as the lean-COMB library is for the present
family, and not the specification.

Section 5.4 is not a nineteenth roadmap. Composition and Lagrange inversion are
already the subject of `FormalLagrangeInversion`, and Axiom's `PowerSeries` is
the formalization that roadmap should cite. `ExponentialFormula`,
`EnumerativeTrees`, and `AlgebraicSeries` depend on it.

Two roadmaps are the ones most likely to need a further split once the
blueprint's numbered results are counted.
`MobiusFunctionsAndArrangements` joins Stanley's §3.11 to the Möbius function,
against Axiom's separate leaf directory.
`CharactersOfSymmetricAndGeneralLinearGroups` joins §§7.17–7.18 to Appendix 2.
Splitting either one stays inside a family of 20. Joining `PPartitions` to the
Eulerian and differential material, below, is the same kind of choice in the
other direction.

### The eighteen

1. `BasicEnumeration`. Stanley §§1.1–1.6 and 1.9. Axiom: `Counting`, and
   `Permutation` except `CycleTypeCard`, `CycleTypeFiber`, and
   `DoubleEulerian`.
2. `IntegerPartitions`. Stanley §§1.7–1.8 and 2.5. Axiom: `Partition`.
3. `SieveMethods`. Stanley §§2.1–2.4, 2.6, and 2.7. Axiom:
   `InclusionExclusion`, and `LatticePath` except `StepSetPath`.
4. `Posets`. Stanley §§3.1–3.8. Axiom: `Poset` except `Eulerian`, `Promotion`,
   and `Differential`.
5. `MobiusFunctionsAndArrangements`. Stanley §§3.9, 3.11–3.14, and 3.18–3.19.
   Axiom: `IncidenceAlgebra` and `HyperplaneArrangement`.
6. `EnrichedPosets`. Stanley §§3.15–3.17 and 3.20–3.21. Axiom:
   `PPartition/{GeneratingFunction,NaturalLabeling,Reciprocity}` and
   `Poset/{Eulerian,Promotion,Differential}`.
7. `FiniteFieldMatrices`. Stanley §1.10. Axiom: `FiniteFieldMatrix`.
8. `RationalGeneratingFunctions`. Stanley §§4.1–4.4 and 4.7. Axiom:
   `RationalSeries`, and
   `Digraph/{Walk,TransferMatrix,VeryPureMonoid,AvoidingWords,BandPermutation,CompositionSum,FreeMonoidGF}`.
9. `EhrhartTheory`. Stanley §§4.5–4.6. Axiom: `Polyhedral`.
10. `ExponentialFormula`. Stanley §§5.1–5.2 and 5.5. Axiom:
    `ExponentialFormula`.
11. `EnumerativeTrees`. Stanley §§5.3 and 5.6. Axiom: the `Tree` files tagged
    Chapter 5, and the `Digraph` files tagged Chapter 5 (`MatrixTree`,
    `Laplacian`, `BEST`, `OrientedTree`, and the De Bruijn files).
12. `AlgebraicSeries`. Stanley §§6.1–6.4. Axiom: `AlgebraicSeries`, the `Tree`
    files tagged Chapter 6, and `LatticePath/StepSetPath`.
13. `NoncommutativeSeries`. Stanley §§6.5–6.7. Axiom: `NoncommutativeSeries`.
14. `SymmetricFunctions`. Stanley §§7.1–7.9 and 7.24. Axiom:
    `SymmetricFunction/{Basis,Cauchy,Omega,ScalarProduct,Specialization,Polya,MatrixCount,PermCyclePartition}`,
    and the three `Permutation` files left out of `BasicEnumeration`.
15. `SchurFunctionsAndRSK`. Stanley §§7.10–7.16, 7.19, and 7.23. Axiom:
    `SymmetricFunction/{Schur,JacobiTrudi,Bialternant,QuasiSymmetric}`, the
    `YoungTableau` files tagged Chapter 7, and the `PPartition` files tagged
    Chapter 7.
16. `PlanePartitions`. Stanley §§7.20–7.22. Axiom: `PlanePartition`.
17. `KnuthEquivalence`. Appendix 1 to Chapter 7. Axiom:
    `YoungTableau/{Knuth,JeuDeTaquin,LittlewoodRichardson,Evacuation}`.
18. `CharactersOfSymmetricAndGeneralLinearGroups`. Stanley §§7.17–7.18 and
    Appendix 2. Axiom: `SymmetricGroupCharacter`, `GLRepresentation`, and
    `SymmetricFunction/{Plethysm,SchurPositive}` together with the other `7A2`
    files.

`Partition` and `RationalSeries` import nothing outside themselves, so they are
real foundations. `HyperplaneArrangement` is a leaf in Axiom, so it becomes the
last part of `MobiusFunctionsAndArrangements` rather than a roadmap with no
consumer. `Tree` is the other Axiom leaf; it stays a roadmap because Cayley's
formula and the matrix-tree theorem are consumed by the Catalan material in
`AlgebraicSeries`.

### Dependencies

```mermaid
flowchart TD
  BE[1 BasicEnumeration]
  IP[2 IntegerPartitions]
  SM[3 SieveMethods]
  PO[4 Posets]
  MO[5 Mobius and arrangements]
  EN[6 Enriched posets]
  FF[7 Finite fields]
  RA[8 Rational series]
  EH[9 Ehrhart]
  LG[FormalLagrangeInversion]
  EX[10 Exponential formula]
  TR[11 Trees]
  AL[12 Algebraic series]
  NC[13 Noncommutative series]
  SF[14 Symmetric functions]
  SC[15 Schur and RSK]
  PP[16 Plane partitions]
  KN[17 Knuth equivalence]
  CH[18 Characters]

  IP --> BE
  BE --> SM
  IP --> SM
  PO --> MO
  BE --> MO
  PO --> EN
  MO --> EN
  IP --> FF
  BE --> FF
  PO --> FF
  RA --> EH
  MO --> EH
  EN --> EH
  LG --> EX
  BE --> EX
  PO --> EX
  MO --> EX
  LG --> TR
  RA --> TR
  BE --> TR
  LG --> AL
  RA --> AL
  TR --> AL
  AL --> NC
  IP --> SF
  EX --> SF
  SF --> SC
  EN --> SC
  BE --> SC
  SC --> PP
  SC --> KN
  EN --> KN
  SC --> CH
  SF --> CH
```

The four that can be written first, depending on no roadmap of this family, are
`IntegerPartitions`, `Posets`, `RationalGeneratingFunctions`, and
`FormalLagrangeInversion`. `BasicEnumeration` depends on `IntegerPartitions`
only for its last layer, the q-binomial form of the major index
(`Permutation/DescentBlocks.lean` imports `Partition.QBinomial`).

`AlgebraicSeries` does not depend on `NoncommutativeSeries`. Several Chapter 6
files in `Tree` import `NoncommutativeSeries.Basic`, but Stanley's Catalan
section is the example section of algebraic series and is proved from the
quadratic equation and Lagrange inversion. The noncommutative proofs stay in
`NoncommutativeSeries` as an alternative.

### Layers inside each roadmap

The layers are the hierarchy a single roadmap has to have. Each one rests on
Mathlib, an earlier layer, or a roadmap named above.

1. **BasicEnumeration.** Words and multisets; compositions and set partitions;
   the twelvefold way; descents, inversions, and the major index; Eulerian
   numbers and increasing trees; pattern avoidance and the cd-index of a
   permutation. The q-binomial form of the major index is the last layer.
2. **IntegerPartitions.** Ferrers diagrams and conjugation; q-binomial
   coefficients; Durfee square and restricted partitions; unimodal sequences
   and V-partitions (§2.5).
3. **SieveMethods.** Inclusion-exclusion; rook polynomials and Ferrers boards;
   the ménage problem; sign-reversing involutions; nonintersecting paths and
   the Lindström–Gessel–Viennot lemma.
4. **Posets.** Graded posets and rank; lattices and distributive lattices;
   order ideals and linear extensions; chains in the subset lattice and the
   partition lattice.
5. **MobiusFunctionsAndArrangements.** The incidence algebra and Möbius
   inversion; the Möbius algebra; R-labelings and the computation rules;
   binomial posets and rank selection; then arrangements, their intersection
   lattices, deletion-restriction, Zaslavsky's theorem, and the Shi
   arrangement.
6. **EnrichedPosets.** Four layers, one per Axiom subdirectory:
   `(P,ω)`-partitions and reciprocity; Eulerian posets and the cd-index;
   promotion and evacuation; differential posets and Young's lattice.
7. **FiniteFieldMatrices.** Gaussian counts of subspaces; the order of
   `GL(n,q)`; orbit types and rational canonical form; the cycle index of
   `GL(n,q)`.
8. **RationalGeneratingFunctions.** Rational series and linear recurrences;
   quasipolynomials and reciprocity; then digraph walks, the transfer matrix,
   and free and very pure monoids.
9. **EhrhartTheory.** Pointed cones and the solution monoid; triangulation;
   Ehrhart quasipolynomials and reciprocity; magic squares and the Birkhoff
   polytope.
10. **ExponentialFormula.** Set-partition decomposition and the exponential
    formula; the compositional formula; exponential structures; the permutation
    form of the cycle index, stated as a polynomial, so that
    `SymmetricFunctions` can cite it when the ring of symmetric functions
    exists. The line-sum examples cite `EhrhartTheory`.
11. **EnumerativeTrees.** Planted forests and Cayley's formula; degree
    sequences; the Laplacian and the matrix-tree theorem; the BEST theorem and
    de Bruijn graphs. The walk and free-monoid vocabulary is cited from
    `RationalGeneratingFunctions`, including `Digraph/Basic.lean` even though
    Axiom tagged that file with Chapter 5.
12. **AlgebraicSeries.** Algebraic series and Puiseux's theorem; the diagonal
    and D-finiteness; Catalan structures, polygon dissections, and the cycle
    lemma. The five tags in `LatticePath/StepSetPath.lean` are the §6.3 path
    layer.
13. **NoncommutativeSeries.** Series in a free monoid; rational and
    recognizable series; the Jacobian and Schützenberger's theorem;
    abelianization back to `AlgebraicSeries`.
14. **SymmetricFunctions.** The ring; the bases `m_λ`, `e_λ`, `h_λ`, `p_λ`;
    the Cauchy identities and the scalar product; `ω` and specializations;
    Pólya's enumeration.
15. **SchurFunctionsAndRSK.** Young diagrams and tableaux; Schur functions,
    Kostka numbers, Pieri, and Jacobi–Trudi; RSK, growth diagrams, and Greene's
    theorem; the fundamental quasisymmetric functions and the expansion of a
    skew Schur function (§7.19, the Chapter 7 half of `PPartition`).
16. **PlanePartitions.** Plane partitions and MacMahon's formula; the
    hook-content formula; reverse plane partitions and symmetric plane
    partitions. The hook-length formula for standard Young tableaux is
    Corollary 7.21.6, and Axiom proves it in `PlanePartition/HookContent.lean`,
    so it lives here even though it counts tableaux.
17. **KnuthEquivalence.** Knuth equivalence and reading words; jeu de taquin
    and rectification; evacuation; the Littlewood–Richardson rule. Evacuation
    cites promotion from `EnrichedPosets`.
18. **CharactersOfSymmetricAndGeneralLinearGroups.** The characteristic map and
    the irreducible characters of `S_n`; the Murnaghan–Nakayama rule;
    polynomial and rational representations of `GL(n)`; Schur–Weyl duality and
    the characters of `SL(n)`; plethysm.

### Statements already owned elsewhere

These are supplier contracts, in the same sense as in `ROADMAP_PLANS.md`. The
roadmap keeps the surrounding Stanley development and does not restate the
owned theorem.

* `FormalLagrangeInversion` owns §5.4. Axiom's witness is
  `PowerSeries/{LagrangeInversion,CompositionalInverse,LaurentCalculus}`.
* `ExponentialFormulaAndLabelledStructures` overlaps `ExponentialFormula`.
* `MobiusFunctionsOfLattices` overlaps the Boolean and partition lattices
  inside `MobiusFunctionsAndArrangements`.
* `TransferMatrixMethod` overlaps the transfer-matrix layer of
  `RationalGeneratingFunctions`.
* `HadamardProductsAndDFiniteSeries` overlaps diagonals and D-finite closure
  inside `AlgebraicSeries`.
* `QSeriesPartitionsAndMockModularForms` and `ArithmeticStatisticsPartIV`
  overlap Gaussian coefficients inside `IntegerPartitions`.
* `ClassicalArithmeticCompletion` overlaps Eulerian numbers, the secant and
  tangent numbers, and rational generating functions over `ℂ`.
* `BienaymeGaltonWatsonTrees`, `SpanningTreesAndShortestPaths`, and
  `RungeKuttaOrderTheoryAndBSeries` overlap pieces of `EnumerativeTrees` and of
  the Catalan layer of `AlgebraicSeries`.
