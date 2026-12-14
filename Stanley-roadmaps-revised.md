# Enumerative combinatorics in TauCeti

## Suggestions on the Stanley roadmap family, draft #6060

Dear Chris,

Thank you for taking up the question of a TauCeti roadmap family for enumerative combinatorics
and for asking for comments on the organization of
[draft #6060](https://github.com/TauCetiProject/TauCetiRoadmap/pull/6060). The draft already
does the most important thing right: where an existing roadmap owns a general theory (symmetric
functions, formal series, Lagrange inversion, representation theory), it lets that roadmap own
the theorems and asks only for the enumerative consequences. My suggestions build on that
choice. They concern three points.

1. **A broader source base.** Let Stanley's *Enumerative Combinatorics* guide the choice of
   topics, but rest every roadmap on at least two independent sources, cite EC2 in its second
   edition, and treat the AxiomMath formalization as prior work rather than as the
   specification ([§1](#1-sources)).
2. **Division by mathematical object.** Six of your ten roadmaps can stay, with your names and
   somewhat narrower scope. Four of them (PermutationStatistics, PPartitionsAndBinomialPosets,
   QuasipolynomialsAndEhrhartTheory and TableauCombinatorics) combine objects with different
   users and divide naturally. With three short amendments to existing roadmaps this gives
   fourteen subject roadmaps in four groups and two companions to open proposals
   ([§2](#2-structure)).
3. **A small first step.** Begin with word statistics, partition products and an amendment to
   StirlingLahAndBellNumbers. They test the proposed division on elementary material before
   the larger geometry and tableau roadmaps are filed ([§3](#3-where-to-start)).

The rest of this letter gives the reasoning and the coordination this needs. Part II sketches
each proposed roadmap with its sources. The appendices hold the detailed milestones for the
two companions and a register that assigns each of AxiomMath's 957 challenge statements to a
proposed owner. The register's data is in
[Stanley-inventory-revised.json](Stanley-inventory-revised.json).

### Codes used in this letter

Proposed subject roadmaps, in four groups:

- Counting:
  - **WS** WordAndPermutationStatistics
  - **YP** PartitionProductsAndShapes
  - **FF** MatricesOverFiniteFields
  - **SR** SieveMethodsAndRookTheory
- Order and geometry:
  - **GL** GradedPosetsAndGeometricLattices
  - **IB** IncidenceAlgebrasAndBinomialPosets
  - **LB** LabelledPosetsAndRankSelection
  - **LE** LatticePointEnumeration
- Composition, trees and words:
  - **EX** ExponentialStructuresAndPartitionLattice
  - **PT** PlaneTreesAndDissections
  - **NS** NoncommutativeRationalAndAlgebraicSeries
- Young diagrams and tableaux:
  - **TAI** TableauAlgorithms
  - **TEN** TableauEnumeration
  - **PP** PlanePartitions
- Companions:
  - **DX** DifferentialPosetSeries, offered to DifferentialPosets
  - **WX** WeightedWalkEnumeration, offered to TransferMatrixMethod

Amendments to existing roadmaps: **FD** (finite distributions) for StirlingLahAndBellNumbers,
**RQ** (recurrences and quasipolynomials) for SymbolicMethodAndCombinatorialClasses and **FR**
(forest degrees) for FormalLagrangeInversion. **FC** (circular decoding of plane forests) is a
milestone inside PT.

Existing and open roadmaps that supply results:

- **ST** StirlingLahAndBellNumbers
- **SM** SymbolicMethodAndCombinatorialClasses
- **LI** FormalLagrangeInversion
- **EF** ExponentialFormulaAndLabelledStructures
- **HD** HadamardProductsAndDFiniteSeries
- **LP** FormalLaurentPuiseux
- **BR** BellPolynomialsAndRiordanArrays (open, #4358)
- **FO** FiniteOperatorCalculus (open, #4385)
- **MO** MobiusFunctionsOfLattices
- **EU** EulerianPosetsAndCdIndex
- **TA** TuttePolynomialAndArrangements
- **DM** DirectedMatrixTreeAndBEST
- **SP** SpanningTreesAndShortestPaths
- **BG** BienaymeGaltonWatsonTrees
- **LGV** NonintersectingPathsAndLGV
- **QS** QSeriesPartitionsAndMockModularForms
- **CA** ClassicalArithmeticCompletion
- **SF** SymmetricFunctions
- **SW** RepresentationTheory/SchurWeyl
- **CG** RepresentationTheory/ClassicalGroups
- **DP** DifferentialPosets (open, #3550)
- **TM** TransferMatrixMethod (open, #3904)

The draft's own roadmaps are cited as PS (PermutationStatistics), GP
(GradedPosetsAndGeometricLattices), PB (PPartitionsAndBinomialPosets), QE
(QuasipolynomialsAndEhrhartTheory), ES (ExponentialStructuresAndPartitionLattice), NC
(NoncommutativeRationalAndAlgebraicSeries) and TB (TableauCombinatorics). FF, SR and PP keep
their codes. A **C-number** C001–C957 is a position in AxiomMath's
[comparator list](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/Comparator/comparator.json).
An **S-number** refers to an item of the [COMB synopsis](SYNOPSIS.md). EC1 and EC2 are the two
volumes of Stanley's *Enumerative Combinatorics*, both in the second edition (2012 and 2023).

## 1. Sources

TauCeti is wary of roadmaps that rest on a single book. The concern is partly copyright and
partly mathematical. A roadmap that follows one text tends to inherit that text's conventions,
order and gaps, and its specification can be checked only by someone who has that book. I
share the concern. AxiomMath may have had a similar consideration in mind: it formalized EC2 from
the 1999 first edition, which Stanley makes freely available, rather than from the 2023 second
edition.

I suggest the following principles for the whole family.

- **Stanley guides the selection.** The topics, and the main results within each topic, are
  those of EC1 and EC2. Stanley's treatment is the most complete and the natural reference
  point.
- **Each specification rests on at least two independent sources.** The working bibliography
  is [COMB-bib.md](COMB-bib.md). I have sent you PDFs of most of its entries. Part II lists
  for each roadmap the sources that cover its material, with page references where I have
  checked them. Please add your own. Where the bibliography is thin I name further standard
  sources below; they are not yet in COMB-bib.md.
- **EC2 is cited in the second edition.** Its supplementary problems provide some new
  targets, for example two in YP. EC2's numbering changed between editions, and AxiomMath's
  comments carry first-edition locators. For example, the hook-length formula is on p. 412
  of the second edition and p. 376 in AxiomMath's comment. In a roadmap, give the theorem or
  section number together with the page, so that a reader with either edition can find it.
- **AxiomMath is prior formalization, not the specification.** Each roadmap states the
  mathematics in its own words, with the objects, conventions and hypotheses it chooses. It
  cites AxiomMath's declarations in a separate provenance section. Part II names the most
  relevant AxiomMath declarations for each roadmap, and the register in Appendix B links
  every challenge statement to its proof.

The bibliography covers counting, formal series, trees and exponential structures well. It
is thin for tableaux and symmetric functions, noncommutative series, Ehrhart theory and
differential posets. These standard sources would close those gaps:

- Bruce E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and
  Symmetric Functions*, 2nd ed., Graduate Texts in Mathematics 203, Springer, 2001.
- William Fulton, *Young Tableaux*, London Mathematical Society Student Texts 35, Cambridge
  University Press, 1997.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University
  Press, 1995.
- David M. Bressoud, *Proofs and Confirmations: The Story of the Alternating Sign Matrix
  Conjecture*, Cambridge University Press, 1999.
- Jean Berstel and Christophe Reutenauer, *Noncommutative Rational Series with Applications*,
  Encyclopedia of Mathematics and its Applications 137, Cambridge University Press, 2011.
- Arto Salomaa and Matti Soittola, *Automata-Theoretic Aspects of Formal Power Series*,
  Springer, 1978.
- Matthias Beck and Sinai Robins, *Computing the Continuous Discretely*, 2nd ed., Undergraduate
  Texts in Mathematics, Springer, 2015.
- Alexander Barvinok, *Integer Points in Polyhedra*, Zurich Lectures in Advanced Mathematics,
  European Mathematical Society, 2008.
- Sergey Fomin, “Duality of graded graphs,” *Journal of Algebraic Combinatorics* 3 (1994),
  357–404.
- Richard P. Stanley, “Differential posets,” *Journal of the American Mathematical Society* 1
  (1988), 919–961.
- Gian-Carlo Rota, “On the foundations of combinatorial theory I. Theory of Möbius functions,”
  *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 2 (1964), 340–368.
- Peter Doubilet, Gian-Carlo Rota and Richard Stanley, “On the foundations of combinatorial
  theory VI. The idea of generating function,” *Proceedings of the Sixth Berkeley Symposium on
  Mathematical Statistics and Probability*, vol. 2, 1972, 267–318.
- Ira M. Gessel, “Multipartite P-partitions and inner products of skew Schur functions,”
  *Contemporary Mathematics* 34 (1984), 289–317.
- Dominique Foata, “On the Netto inversion number of a sequence,” *Proceedings of the American
  Mathematical Society* 19 (1968), 236–240.
- Miklós Bóna, *Combinatorics of Permutations*, 2nd ed., CRC Press, 2012.
- Jay R. Goldman, J. T. Joichi and Dennis E. White, “Rook theory I. Rook equivalence of Ferrers
  boards,” *Proceedings of the American Mathematical Society* 52 (1975), 485–492.
- Kent E. Morrison, “Integer sequences and matrices over finite fields,” *Journal of Integer
  Sequences* 9 (2006), Article 06.2.1.
- Jason Fulman, “Random matrix theory over finite fields,” *Bulletin of the American
  Mathematical Society* 39 (2002), 51–85.
- Martin Aigner, *Combinatorial Theory*, Grundlehren der mathematischen Wissenschaften 234,
  Springer, 1979.
- Garrett Birkhoff, *Lattice Theory*, 3rd ed., American Mathematical Society Colloquium
  Publications 25, 1967.
- Michael Drmota, *Random Trees*, Springer, 2009.

Two of these (Stanley 1988 and Doubilet–Rota–Stanley) share an author with EC. They are
separate sources with their own proofs and conventions, but they should not be the only
second source for a roadmap. For differential
posets Fomin's paper is the independent one.

## 2. Structure

### What changes

The list below gives each of your ten roadmaps, where its parts go, and in parentheses how
many of AxiomMath's challenge statements each part carries. These numbers measure where to start looking, not
the size of a roadmap.

- **PermutationStatistics**
  - §§1–4, 5.1 → WS (33)
  - §§5.2–5.3 → YP (7)
  - §§0.2–0.3, 6.1 → FD in ST (10)
  - §0.1 (coefficientwise convergence) → SM (2)
  - §6.2 → RQ in SM (1)
- **MatricesOverFiniteFields**
  - all sections → FF (14)
- **SieveMethodsAndRookTheory**
  - §§1–3 → SR (17)
  - §4 (unimodal sequences) → YP (3)
  - §5 (grid, crossing lemma, determinant) → LGV (1)
- **GradedPosetsAndGeometricLattices**
  - §§1–3 → GL (38)
  - §§4–5 → IB (17)
- **PPartitionsAndBinomialPosets**
  - §§1.1, 3 (zeta, binomial posets) → IB (31)
  - §§1.2–2.4 (ranks, labellings) → LB (29)
  - §4 (promotion) → TAI (7)
- **QuasipolynomialsAndEhrhartTheory**
  - §§1–2 → RQ in SM (15)
  - §§3–8 → LE (63)
- **ExponentialStructuresAndPartitionLattice**
  - §§1–2, 4–5 → EX (28)
  - §3 → FR in LI (8)
- **NoncommutativeRationalAndAlgebraicSeries**
  - §1 (forest codes, bracketings) → PT (13)
  - §2 (walks, step sets) → WX (3)
  - §§3–5 → NS (47)
- **TableauCombinatorics**
  - §§1–2, 4 → TAI (73)
  - §§3, 5 → TEN (33)
- **PlanePartitions**
  - all sections → PP (7)

Six roadmaps stay with your names and a narrower scope: MatricesOverFiniteFields,
SieveMethodsAndRookTheory, GradedPosetsAndGeometricLattices,
ExponentialStructuresAndPartitionLattice, NoncommutativeRationalAndAlgebraicSeries and
PlanePartitions. Four are divided.

- **PermutationStatistics** asks three different questions about a map between finite ordered
  sets. What survives relabelling its source or target? How many inversions does its word
  have? Which shapes occur as its fibre sizes? These share elementary counting but serve
  different users: occupancy models (FD), labelled posets (WS) and Young's lattice (YP).
- **PPartitionsAndBinomialPosets** combines incidence algebra, which serves every poset, with
  P-partitions, which serve quasisymmetric functions. IB takes the first, together with
  GradedPosets §§4–5. LB takes the second.
- **QuasipolynomialsAndEhrhartTheory** begins with rational series and recurrences. Those
  belong next to SymbolicMethod's rational functions, where every user of linear recurrences
  will look. LE keeps the polyhedral part.
- **TableauCombinatorics** contains both the algorithms (insertion, jeu de taquin, promotion)
  and the enumeration that uses them. TEN and PP need the algorithms in different ways. A
  separate TAI lets each consume it without the other.

PT gathers plane trees from NC §1 and EC2 §5.3, and WX takes the walk material of NC §2.

### Why more roadmaps

The proposal has sixteen roadmaps where the draft has ten, plus three amendments. The cost is
coordination. The benefit is reuse: each new roadmap should provide a result that another
project can use without formalizing the rest of Stanley. The forest case shows this. A reader
who starts with LI's prescribed-root count finds its weighted strengthening (FR) in the same
section. A user of Abel polynomials gets their forest interpretation without a second forest
type. In the same way, RQ puts the quasipolynomial criterion where users of linear
recurrences look, and FD puts the refined twelvefold way next to the Stirling numbers it
refines.

The four groups give the family its shape. Within each group the roadmaps share objects:
maps and words in Counting, finite posets in Order and geometry, series under composition in
the third group, and Young diagrams in the fourth. Across groups the interfaces are a few named
results, shown in the diagram in [§3](#3-where-to-start). If TauCeti allows it, a short index
page for the family would make the grouping visible in the repository as well.

The roadmaps differ in size. PP and YP are small, and TAI and LE are large. PP could join TEN,
but PlanePartitions is already your roadmap with its own audience, so I would keep it.

### Counts

AxiomMath reports **910 definitions and results**, represented by **957 challenge
statements** in 272 source modules. A book result can have several parts, and a challenge
statement can be an unfolded definition, a witness or an auxiliary lemma. Of the 957:

- **485** go to the sixteen proposed roadmaps;
- **445** go to existing or open roadmaps, including 34 through the amendments FD (10), RQ (16)
  and FR (8);
- **27** point directly to library results, 12 in Mathlib and 15 in TauCeti.

A roadmap may need further lemmas, and a library result may need a conversion or a converse.
The equivalence of each pair of statements has not been checked in Lean.

## 3. Where to start

I would begin with **WS, YP and FD**. They are elementary, they divide PermutationStatistics
along the seam proposed above, and they test whether the division works before the longer
roadmaps are filed. After them:

- file GL, FF and SR, each independently;
- file the RQ amendment together with LE;
- IB and LB can then use GL's ranks and FF's flags;
- EX can start once the partition order is fixed; FR, PT and NS do not depend on EX;
- start TAI once the insertion interface with SchurWeyl is agreed; TEN and PP follow;
- file the companions DX and WX when their authors agree on the shared definitions.

An arrow in the diagram means that one named result is consumed. A late application on the
left therefore need not delay the work on the right. YP, SR and NS consume nothing from the
other new roadmaps.

```mermaid
flowchart TD
  FD["ST + FD fibre profiles"] --> BR["BR weighted profiles"]
  BR --> EX["EX Bell coefficients"]
  WS["WS word statistics"] --> FF["FF flag counts"]
  WS --> LB["LB descent enumerators"]
  FF --> LB
  WS --> TEN
  GL["GL ranks and partitions"] --> IB["IB interval enumeration"]
  GL --> EX
  GL --> LE["LE face intervals and Ehrhart"]
  IB --> EX
  RQ["SM + RQ rational reciprocity"] --> LE
  LB --> SF5["SF quasisymmetric expansion"]
  EX --> MO["MO partition formula"]
  DM["DM directed minor"] --> FR["LI + FR forest polynomial"]
  FR --> FO["FO Abel interpretation"]
  LI["LI word expansion"] --> PT["PT plane trees"]
  BG["BG forest words"] --> PT
  TM["TM circular codes"] --> PT
  SW["SW insertion"] --> TAI["TAI tableau algorithms"]
  TAI --> TEN["TEN descent and shape counts"]
  SM6["SM two-row Dyck words"] --> TEN
  SF3["SF skew descent predicate"] --> TEN
  TAI --> PP["PP plane partitions"]
  SF["SF box theorem"] --> PP
  DP["DP commutator and ranks"] --> DX["DX operator series"]
  YP["YP cover count"] --> DX
  HD["HD rational Hadamard product"] --> WX["WX composition sums"]
  TM --> WX
  DM --> WX
  YP ~~~ SR["SR sieve and rooks"]
  SR ~~~ NS["NS noncommutative series"]
```

## 4. Coordination

### Amendments

File each amendment in the same submission as the roadmap that first uses it. Change the
host's milestones, `Suggested.lean` statements and dependency lists together. Where an
existing statement already suffices, name it in the consumer's prerequisites instead.
Section numbers below refer to the host at
[roadmap main 7cf6c13](https://github.com/TauCetiProject/TauCetiRoadmap/tree/7cf6c13cf0d8e939fb5261c5a546db70c459368d)
or to the open proposal named. BR and FO are my own open proposals; for them the links go to
the texts in this repository.

1. **Occupancy and word statistics (with FD and WS).** Add FD to
   [StirlingLahAndBellNumbers](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/StirlingLahAndBellNumbers/README.md)
   after §3.2. Keep `card_surjective_eq_factorial_mul_stirlingSecond` as the onto case.
   Factor any map through its image to count maps by image size. State the profile
   refinement first as a bijection between such maps and pairs consisting of a partition of
   the source and an injection of its blocks into the target. In
   [BellPolynomialsAndRiordanArrays](Roadmaps/BellPolynomialsAndRiordanArrays/README.md)
   ([#4358](https://github.com/TauCetiProject/TauCetiRoadmap/pull/4358)) §4.2, apply
   `Finpartition.card_filter_map_card_parts_eq_bell` to that bijection to evaluate the
   product. BR imports ST; the proof in ST needs no Bell polynomials. ST §4.5 keeps the
   Eulerian–Stirling identity, and WS proves that its descent statistic gives the Eulerian
   numbers used there.
2. **Recurrences and lattice points (with RQ and LE).** Add RQ after §2.3 of
   [SymbolicMethodAndCombinatorialClasses](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymbolicMethodAndCombinatorialClasses/README.md),
   with the two-sided finite-difference criterion next to the polynomial case. Give separate
   conclusions for the eventual recurrence and the exact quasipolynomial, so that LE can use
   the latter at zero. In
   [HadamardProductsAndDFiniteSeries](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md)
   §2.1, equate the least recurrence order valid from the start with the dimension of the
   shift span, with the zero sequence as the order-zero case. A sequence supported only at
   index zero, with nonzero value there, has eventual order zero and shift dimension one. In
   §2.2 add finite nonempty Hadamard products by induction from
   `Sequences.IsRational.hadamard`. State separately the positive-degree unit $x/(1-x)$ for
   inputs with zero constant coefficient, which WX needs.
3. **Labelled forests and plane trees (with FR and PT).** Extend
   [FormalLagrangeInversion](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/FormalLagrangeInversion/README.md)
   §§7.2–7.3 with FR. Prove the coefficient identity for a prescribed root set and derive the
   existing `mul_card_rootedForests_top` for $n>0$ by specializing the weights. For $n>0$
   with no roots, use the absence of a terminal root. For $n=0$, handle the unique empty
   forest directly. In [FiniteOperatorCalculus](Roadmaps/FiniteOperatorCalculus/README.md)
   ([#4385](https://github.com/TauCetiProject/TauCetiRoadmap/pull/4385)) §5.4, add the forest
   interpretation of `abelPolynomial` at $z=-1$ as a corollary of FR; LI stays independent
   of FO. Promote the word reindexing after LI §5.2 to a named theorem. PT then specializes
   the tree and forest expansions to allowed degrees.
4. **Incidence and substitution (with EX).** BR §6.4,
   `expRiordanArray_one_eq_eval_partialBell`, identifies the Bell matrix of a series $f$ with
   zero constant term with the exponential Riordan array $[1,f]$ over a commutative
   $\mathbb Q$-algebra. EX identifies its lower-interval sum at fixed block count with that
   matrix entry. BR's `PowerSeries.eval_partialBell_subst` then checks the order of
   multiplication in EX. Keep the partition lattice out of the general series theorem.
5. **Tableaux and bounded arrays (with LB, TEN and PP).** Amend
   [SymmetricFunctions](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md)
   in three places.
   - In §5.2, factor the disjoint decomposition by linear extensions out of the
     quasisymmetric expansion. LB owns the finite labelled poset and the decomposition
     (C797). SF uses the single-word sum (C796) to turn it into the fundamental expansion
     (C798). Use the existing increasing convention. LB never needs a quasisymmetric ring.
   - In §5.3, export the descent predicate on standard skew tableaux separately from Gessel's
     expansion. TEN uses that predicate for both tableaux of a permutation. Add to SM
     §§6.3–6.4 the bijection from two-row standard tableaux to Dyck words, and the fact that a
     change of row from top to bottom is a peak. TEN identifies this local condition with
     SF's descent predicate and deduces the Narayana refinement. Neither SM nor SF needs the
     counting results of TEN.
   - In §3.5, keep `sum_planePartition_mul_prod` on antitone maps
     `Fin a × Fin b → Fin (c + 1)`, with both sides multiplied out in $\mathbb Z[q]$. Name the
     equivalence with rectangular tableaux and its size shift $b\binom a2$ for entries
     numbered from zero. PP proves that zero extension and restriction are inverse between
     this finite type and its own box-bounded arrays, preserving weight. This gives one proof
     of MacMahon's formula and lets SF use §3.2 alone.

For each amendment, check both directions of every claimed equivalence, and include the
boundary cases in the host's checks.

### Results that stay where they are

Several parts of the draft belong to existing roadmaps and should stay there. Discuss the
section numbers below with the authors of those roadmaps.

- **Formal series.** Coefficientwise convergence (C003–004) belongs in SM, alongside S 1.1.
  The arbitrary-denominator comparison stays in SM 2.1. The labelled operations and cycle
  indicator stay in EF 1.3–1.4 and 2.4, and the extension-field, differential and Puiseux
  work in HD and LP. HD 4.2 owns the bivariate rational diagonal over any field (EC2, Theorem
  6.3.3, p. 195). AxiomMath proves it via words, which would make it depend on NS; the
  [direct proof in COMB](COMB/DFinite/Diagonal.lean) avoids that dependency. Sources: EC2
  §5.1, pp. 1–8 and §6.1, pp. 174–182; Flajolet and Sedgewick, pp. 103–104; Kauers and Paule,
  p. 124; S 2.5–2.7 and 4.5–4.6.
- **Order.** Möbius signs and R-labellings stay in MO, flag relations and affine span in EU,
  and the finite-field method, general position and Shi arrangements in TA. MO's partition
  formula uses GL's ranks and EX's partition intervals, so EX proves the interval
  decomposition before any use of that formula. Sources: EC1 §3.11, pp. 281–291; Ardila,
  *Handbook*, pp. 108–109.
- **Paths and graphs.** The grid specialization (C108) goes to
  [NonintersectingPathsAndLGV](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/NonintersectingPathsAndLGV/README.md).
  Prove that the endpoint condition excludes all other matchings before removing signs (EC1,
  Theorem 2.7.1, p. 217). The eigenvalue normalization and the de Bruijn application stay
  with DM, including the fixed starting edge in BEST (EC2 §5.6, p. 55; Ardila, *Handbook*,
  pp. 52–55).
- **Symmetric functions.** SF keeps 1.6–1.7 for kernels and finite bases, 2.5 for Pieri, 3.6
  for specializations, 4.8 for cycle indices and 5.6 for the symmetric image in
  quasisymmetric functions. The finite box evaluation (C819) stays in SF §3.5, and PP
  converts it to finitely supported arrays. S 7.11 and Comtet, p. 207, give tests on
  elementary and complete functions. Compare EC2, Theorem 7.19.4, p. 395, and Kung, Rota and
  Yan, p. 232, for the determinantal viewpoint.
- **Appendix 2 of EC2.** CG keeps the rational general linear group, determinant twists,
  restriction to the special linear group and the model representation. SW supplies
  Schur–Weyl theory, CG supplies character evaluation, and SF §6 owns the wreath embedding and
  the characteristic of the induced character. Test plethysm on cycle indices before applying
  it to characters (EC2, Theorems A2.1.5 and A2.2.3, pp. 720 and 724; Bergeron, Labelle and
  Leroux, pp. 87 and 314). These examples cover the combinatorial input; the representation
  theorems need the further hypotheses of Appendix 2.

Your draft also relies on open proposals for the
[lattice of flats](https://github.com/TauCetiProject/TauCetiRoadmap/pull/5478),
[rational polyhedra](https://github.com/TauCetiProject/TauCetiRoadmap/pull/4685),
[block types](https://github.com/TauCetiProject/TauCetiRoadmap/pull/4358),
[conjugacy classes in finite general linear groups](https://github.com/TauCetiProject/TauCetiRoadmap/pull/3027)
and [representation-theory interfaces](https://github.com/TauCetiProject/TauCetiRoadmap/pull/5317).
An open supplier is a coordination point. Check its statements against the libraries before
an implementation imports them.

### Companions

DX and WX are offered to the authors of
[DifferentialPosets, #3550](https://github.com/TauCetiProject/TauCetiRoadmap/pull/3550) and
[TransferMatrixMethod, #3904](https://github.com/TauCetiProject/TauCetiRoadmap/pull/3904),
either as additions to those proposals or as separate roadmaps beside them. They do not depend
on acceptance of the rest of this family. Agree on the shared definitions with those authors
before filing. Appendix A gives their milestones in full, because they are new targets with
no counterpart in your draft.

---

# Part II. The proposed roadmaps

Each sketch gives the scope, the main targets and checks, the sources, and the prior
formalization. Page numbers for EC1 and EC2 are those of the second editions. *Handbook* is
Bóna (ed.), *Handbook of Enumerative Combinatorics* (2015), cited by chapter author. Sources
marked † are not yet in COMB-bib.md (see [§1](#1-sources)). A COMB link gives a proved
theorem of this project that can be compared or reused; [COVERAGE.md](COVERAGE.md) has the
details.

## Counting

### FD · Finite distributions (amendment to StirlingLahAndBellNumbers)

**Scope.** Functions from an $n$-set to an $m$-set and their orbits when the source, the
target or both are relabelled, separately for all maps, injections and surjections. Explicit
bijections with occupancy vectors, set partitions and integer partitions; the existing
Stirling results give the numerical values. Unit-step paths are words of prescribed content,
which gives the multinomial count. Weak compositions are occupancy vectors, and bounded ones
are submultisets of given size. For compositions with positive parts, compare the separator
bijection in S 10.10 with Aigner, Exercise 3.64, p. 132, and EC1 §1.2, p. 18.

**Main target.** Refine the twelvefold way by the numbers $a_j$ of nonempty fibres of size
$j$. For $\sum_j ja_j=n$ and $k=\sum_j a_j\le m$, the number of maps with both sets labelled is

$$
m^{\underline{k}}\,\frac{n!}{\prod_{j\ge1}(j!)^{a_j}\,a_j!}.
$$

Form the blocks first, then inject them into the boxes. The empty case, one map for $n=m=0$,
is included. Summing at fixed $k$ gives the occupancy count $m^{\underline k}S(n,k)$ and a
test for the partial Bell polynomials of EX.

**Sources.** EC1, Proposition 1.2.1, p. 22, and the twelvefold way, p. 73. Aigner, p. 34,
organizes the distributions. Charalambides, *Enumerative Combinatorics* (2002), pp. 340–343,
gives the occupancy interpretation, and his *Combinatorial Methods in Discrete Distributions*
gives the probabilistic setting. S 8.3 covers weighted blocks.

**Prior formalization.** AxiomMath [`ncard_latticePaths`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/LatticePath/UnitStep.lean#L84) and [`card_quot_ballsEquiv`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Counting/TwelvefoldWay.lean#L142).

### WS · WordAndPermutationStatistics

**Scope.** The inversion table bijection, record and cycle correspondences, counts of
permutations whose descents lie in a given set, and the distribution of inversions on words of
fixed content. Export the latter as a polynomial $q$-multinomial, usable at $q=1$ without
division. Foata's equidistribution of inversions and major index, then the joint statistic
identities, increasing-tree correspondences, avoidance examples and the cd-index of
permutations.

**Conventions and checks.** Define descents by adjacent positions, and state the shift from
zero-based indices before summing them for the major index. Require Foata's map to preserve
the inverse descent set. Compare the descent polynomial coefficientwise with S 7.9 and derive
Worpitzky's identity with the same indexing; [COMB's Eulerian results](COMB/Stirling/Eulerian.lean)
include `card_descents_eq_eulerian`. Test alternating permutations against S 14.6.

**Sources.** EC1, Proposition 1.4.6, p. 35, Theorem 1.4.8, p. 38, and Proposition 1.7.1,
p. 56. Aigner, pp. 27–29 and 40, treats inversions and words over a multiset. Graham, Knuth and
Patashnik, pp. 267–269, count ascents; complementing the values turns ascents into descents.
Foata (1968)† gives the original bijection, and Bóna, *Combinatorics of Permutations*†, treats
the statistics and pattern avoidance.

**Prior formalization.** AxiomMath [`sum_X_pow_maj`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/MajorIndex.lean#L640) and [`sum_wordsOf_X_pow_numInversions`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/QBinomial.lean#L530).

### YP · PartitionProductsAndShapes

**Scope.** Partitions as row lengths, column counts and multiplicities. Conjugation, products
with bounded multiplicities, partitions in a rectangle, the two-variable Durfee identity, and
the applications to unimodal sequences and V-partitions. Use the Gaussian polynomial of
S 10.5, and compare the diagonal hooks with the
[self-conjugacy bijection](COMB/Partitions/SelfConjugate.lean) of S 10.9.

**Two second-edition targets** (EC2, supplementary problems 1–2, p. 575, solutions p. 626).

- *Cover pairs in Young's lattice.* For a partition of $n$, an addable box chooses either a
  new row or a distinct positive row length $d$. Delete one row of length $d$, taking $d=0$
  for a new row. The inverse restores that row and adds the box to the first row of that
  length. Thus the number of cover pairs starting at rank $n$ is $\sum_{j=0}^n p(j)$. For
  $n=0,1,2,3$ this gives $1,2,4,7$. Compare the coefficient of $x$ in DX 4 for $r=1$.
- *Fixed Durfee square.* For Durfee square of side exactly $s$, removing the square leaves two
  partitions with parts at most $s$, after conjugating one of them. The series is
  $q^{s^2}/\prod_{i=1}^s(1-q^i)^2$.

Both checks include the empty diagram.

**Sources.** EC1, Proposition 1.8.6, p. 65, and §2.5, p. 211. Aigner, pp. 38 and 126, treats
partitions in a rectangle. Pak, *Partition bijections, a survey*, pp. 13 and 22, gives the
Durfee and odd-versus-distinct bijections. Andrews, *The Theory of Partitions*, treats
Gaussian polynomials.

**Prior formalization.** AxiomMath [`tsum_monomial_count_mem_eq_tprod`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/Restricted.lean#L225), [`inv_tprod_one_sub_eq_tsum_durfee`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/DurfeeSquare.lean#L723) and [`powerSeries_numVPartitions_eq`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/UnimodalSequence.lean#L299) give related identities. The cover-pair bijection has no AxiomMath counterpart; it is a new target.

### FF · MatricesOverFiniteFields

**Scope.** First, count subspaces and flags of prescribed dimensions over a field with $q$
elements, and count bases adapted to a flag. Compare with WS's $q$-multinomial evaluated at
$q$, and give the trace-zero application through triangular cells. Export the flag counts
early, since LB uses them. Next, classify endomorphisms by partitions indexed by monic
irreducible polynomials, prove the primary centralizer formula and assemble the cycle index.
Excluding the factor $X$ gives the invertible matrices.

**Checks.** Specializing to scalar matrices must give the full general linear group.
Restricting to nilpotent matrices must give the single primary factor $X$.

**Sources.** EC1, Propositions 1.7.2–1.7.3, pp. 57–59, and §1.10, pp. 81–89. Aigner,
Exercises 1.74 and 5.37, pp. 43 and 201, gives the subspace count and the Möbius function of
the subspace lattice. Ardila, *Handbook*, p. 73. Compare S 10.5. Morrison (2006)† collects
the matrix counts with their generating functions, and Fulman (2002)† develops the cycle index.
The centralizer calculation needs the module structure that Stanley uses.

**Prior formalization.** AxiomMath [`card_finrank_eq_qBinom_eval`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/SubspaceCount.lean#L115), [`card_completeFlag`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/BruhatDecomposition.lean#L477) and [`centralizerCount_eq_prod`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/CentralizerCount.lean#L53).

### SR · SieveMethodsAndRookTheory

**Scope.** The weighted sieve, cancellation by involutions and the involution principle. For
a board in an $n\times n$ square, with $h_j$ the number of permutations with exactly $j$ hits
and $r_k$ the number of placements of $k$ nonattacking rooks, prove

$$
\sum_j h_j t^j=\sum_k r_k\,(n-k)!\,(t-1)^k
$$

by marking a subset of the hits. Then circular exclusions, the ménage problem, Ferrers
factorization and rook equivalence. Export the factorization in the falling-factorial basis
for normal ordering.

**Check.** The empty board gives $n!$ permutations with no hits.

**Sources.** EC1, Theorem 2.4.1, p. 207. Riordan, *An Introduction to Combinatorial Analysis*,
pp. 163–168 and 180, treats the exclusions, boards and hits. Mansour and Schork, p. 39, give
the rook interpretation of normal ordering. Goldman, Joichi and White (1975)† prove the
Ferrers factorization and rook equivalence. Start from S 4.3 and
[COMB's finite subset inversion](COMB/GeneratingFunctions/Inversion.lean).

**Prior formalization.** AxiomMath [`hitPolynomial_eq_sum_rookNumber`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/RookPolynomial.lean#L313) and [`sum_rookNumber_mul_descPochhammer_ferrersBoard`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/FerrersBoard.lean#L231).

## Order and geometry

### GL · GradedPosetsAndGeometricLattices

**Scope.** Ranks from covers, for products, ideals, subspaces and flats, using Mathlib's
order, grading, lower-set and finite-partition types. The representation of a finite
distributive lattice by the ideals of its join-irreducibles; for the locally finite extension,
state the finiteness conditions on principal ideals explicitly. Modularity criteria, relative
complements, and the geometric lattice of flats of a vector configuration.

**Export and check.** The order isomorphism between set partitions and flats of the complete
graphic matroid, with rank $n-\#\text{blocks}$ and finer partitions below coarser ones.

**Sources.** EC1, §§3.4–3.5, pp. 252–256, and §3.10, p. 277. Kung, Rota and Yan,
pp. 168–169, treat the partition lattice as a geometric lattice. Ardila, *Handbook*, p. 127,
gives the interpretation by flats. Aigner, *Combinatorial Theory*†, and Birkhoff, *Lattice
Theory*†, are the classical references for modular and geometric lattices. GL supplies
examples for S 4.4.

**Prior formalization.** AxiomMath [`isGeometricLattice_flats`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Lattice/Flats.lean#L244) and [`lowerSet_distrib_coe_sup_coe_inf_coe_bot`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Lattice/Distributive.lean#L57).

### IB · IncidenceAlgebrasAndBinomialPosets

**Scope.** Transport along isomorphisms of intervals and units of the incidence algebra.
Powers of zeta count multichains; prove the zeta polynomial formula, stating the endpoint
conventions separately for bounded intervals and for general finite posets. Alternating chain
counts, the order complex, the Möbius algebra and crosscuts.

**Binomial posets.** Let $B(n)$ count the maximal chains in each interval of length $n$.
Counting chains through rank $k$ shows that such an interval has $B(n)/(B(k)B(n-k))$ elements
of rank $k$. Over $\mathbb Q$, send a function of interval length to $\sum_n f(n)x^n/B(n)$ and
prove that convolution becomes multiplication. Test Boolean and subspace lattices, then
treat periodic rank selections and their descent enumerators.

**Sources.** EC1, Proposition 3.7.1, p. 264, §3.9, p. 275, §3.12, p. 291, and §3.18, p. 324.
Kung, Rota and Yan, pp. 106–107 and 121, give the triangular-matrix and zeta-power
interpretations. Aigner, Theorem 5.5, p. 194, complements S 4.4. Rota (1964)† began the
modern theory, and Doubilet, Rota and Stanley (1972)† introduced binomial posets. Use
[COMB's inversion theorems](COMB/GeneratingFunctions/Mobius.lean) for the converse on finite
lower ideals.

**Prior formalization.** AxiomMath [`zeta_pow_apply`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/Basic.lean#L343), [`eval_zetaPolynomial`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/ZetaPolynomial.lean#L332) and [`IsBinomialPoset.coe_reducedIncidenceAlgebra`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/BinomialPoset.lean#L849).

### LB · LabelledPosetsAndRankSelection

**Scope.** Flag counts of a finite graded poset and their subset transform. Rank selection in
Boolean and subspace lattices expressed through descent sets, with FF supplying the subspace
flags. For a finite poset with distinct labels, split its compatible maps into disjoint cones
indexed by linear extensions. Export the multivariate series indexed by elements, its
principal specialization and the bounded order polynomial.

**Reciprocity and checks.** Prove $\Omega_\omega(-m)=(-1)^{|P|}\,\Omega_{\bar\omega}(m)$ for
complementary labellings, with the same target chain of size $m$ on both sides. Check weak
against strict maps on a chain.

**Boundaries.** The fundamental quasisymmetric expansion stays in SymmetricFunctions
(amendment 5), and the polytope interpretation for natural labellings belongs to
OrderAndChainPolytopes.

**Sources.** EC1, Theorem 3.13.1, p. 294, and §3.15, pp. 301–305. Ardila, *Handbook*,
pp. 77–79 and 107, links order polynomials with polytopes. Adin and Roichman, *Handbook*,
pp. 903–904, give the tableau example of linear extensions. Gessel (1984)† develops
P-partitions with the quasisymmetric expansion. S 4.3 and 7.9 provide the subset transform and
the specialization to antichains.

**Prior formalization.** AxiomMath [`flagH_submodule_eq_sum`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/RankSelection.lean#L728), [`compatGF_mul_compatDen`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/GeneratingFunction.lean#L303) and [`isPOmegaPartition_iff`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L49).

### RQ · Recurrences and quasipolynomials (amendment to SymbolicMethodAndCombinatorialClasses)

**Scope.** Begin with coefficient comparison and S 4.2. Separate a finite exceptional prefix
from the proper fraction. Characterize the minimal eventual recurrence by the reduced
denominator normalized at zero, and compare the expansions at zero and at infinity.

**Quasipolynomials.** Over $\mathbb C$, the quasipolynomials of period dividing $m$ and degree
at most $d$ are exactly the sequences whose series is a **proper** fraction with denominator
dividing $(1-x^m)^{d+1}$. Read the least period from the poles that remain after
cancellation, taking period one for the zero sequence. Include the criterion for polynomials
by iterated differences on all integers, which is needed for evaluation at negative
arguments.

**Sources.** EC1, Theorem 4.1.1, pp. 464–465, and Proposition 4.4.1, p. 474. Kauers and
Paule, Theorems 3.1 and 4.3, pp. 47 and 74, separate polynomial sequences from recurrences
over arbitrary fields. Wilf, *generatingfunctionology*, and Flajolet and Sedgewick treat
rational generating functions. [COMB's rational series](COMB/GeneratingFunctions/Rational.lean)
provide `exists_mk_eq_mul_inv_iff` under a nonzero constant term.

**Prior formalization.** AxiomMath [`exists_polynomial_iff_fwdDiff_iter_eq_zero`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Counting/FiniteDifference.lean#L167), [`tfae_isCoprime_not_exists_shorter_recurrence_degree_eq`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/MinimalRecurrence.lean#L293) and [`isQuasipolynomialDegLE_iff_exists_mk_mul_one_sub_X_pow_pow`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/Quasipolynomial.lean#L239).

### LE · LatticePointEnumeration

**Scope.** The rational cone of nonnegative solutions, equivalences by slack variables,
triangulations and face intervals. Lattice points in simplicial cones by half-open
parallelepipeds. Prove reciprocity before specializing, and require a positive grading for
finite coefficients.

**Ehrhart theory.** Homogenize a nonempty bounded rational polytope $P$ of relative dimension
$d$. Prove that $L_P$ is a quasipolynomial with period dividing a denominator of $P$, and that
$L_P(-m)=(-1)^d L_{\operatorname{relint}P}(m)$ for $m>0$. For a lattice polytope, compute the
leading coefficient as the volume in the affine lattice, normalized so that a fundamental
domain has volume one. A point has count one, also at $m=0$.

**Application.** Ordinary and symmetric magic squares, with the monoid of line sums treated
independently of the Ehrhart calculation.

**Sources.** EC1, §4.5, p. 484, and §4.6, pp. 488–496. Ardila, *Handbook*, pp. 102–105,
includes polytopes of lower dimension. Beck and Robins† give a complete elementary treatment,
including magic squares, and Barvinok† the algorithmic theory. Use S 4.2 through RQ.

**Prior formalization.** AxiomMath [`paraSet_finite_and_paraSetBar_finite`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/SimplicialMonoid.lean#L78), [`exists_polynomial_natDegree_eval_eq_magicCount`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/BirkhoffPolytope.lean#L1002) and [`exists_natDegree_lt_ehrhartSeries_mul_ehrhartDenominator`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/EhrhartQuasipolynomial.lean#L62).

## Composition, trees and words

### EX · ExponentialStructuresAndPartitionLattice

**Scope.** Lower intervals of the partition lattice are products over blocks, and upper
intervals are partition lattices of the block set. For multiplicative functions over a field
of characteristic zero, with convolution taken in lower-then-upper order, prove

$$
E_{f*g}=E_g(E_f)
$$

for the exponential series of their interval values, starting at size one. The order of the
factors is **reversed**. As a direct check, the coefficient at size $n$, in exponential
normalization, is $\sum_k g(k)\,B_{n,k}(f(1),f(2),\ldots)$. Compare the
[partial Bell polynomial sum](COMB/Bell/Polynomial.lean) of S 8.3 with the
[exponential Riordan product](COMB/RiordanArray/Exponential.lean) of S 12.5. The group law
needs invertible linear coefficients; the convolution formula also holds with linear
coefficient zero.

**Exponential structures.** Types and the denominator sequence, the examples by matched
partitions, and matrices with fixed line sums. Here the output is a decomposition into
components; LE counts all such matrices as the line sum varies.

**Sources.** EC2, Theorem 5.1.11, p. 8, Definition 5.5.1, p. 45, Example 5.5.2(d), p. 47,
Theorem 5.5.4, p. 48, and Proposition 5.5.8, p. 52. Comtet, pp. 133–134, gives the Bell
coefficients. Bergeron, Labelle and Leroux, pp. 40–46 and 96, give substitution and weights.
Pitman treats partial Bell polynomials and exponential formulas from the probabilistic side.

**Prior formalization.** AxiomMath [`exists_orderIso_Icc_inducedBlockPartition`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/PartitionLatticeInterval.lean#L297), [`multiplicativeEGF_mul`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/MultiplicativeFunction.lean#L498), [`isExponentialStructure_iff`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L90) and [`sqFactorialSeries_numByIrreducibleType_eq_exp`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/LineSumIrreducible.lean#L365).

### FR · Forest degrees (amendment to FormalLagrangeInversion)

**Scope.** Model a rooted forest by a parent function that terminates at the roots. Adjoining
one vertex above all roots identifies it with a planted tree with specified neighbours. Use
the directed matrix-tree minor to count forests on $V$ with a prescribed nonempty root set
$R$.

**Main target.** Write $n=|V|$ and $k=|R|$, and mark each child by its parent's variable. For
$k<n$,

$$
\sum_F\prod_{v\in V}x_v^{\#\mathrm{children}_F(v)}
=\Bigl(\sum_{v\in R}x_v\Bigr)\Bigl(\sum_{v\in V}x_v\Bigr)^{n-k-1},
$$

and for $k=n$ the polynomial is one. Summing over root sets of size $k$ gives
$\binom{n-1}{k-1}(\sum_v x_v)^{n-k}$, and comparing coefficients gives both the ordered degree
sequences and the types.

**Checks.** For $n=3$ and $R=\{1\}$ the three trees give $x_1(x_1+x_2+x_3)$. At all weights
equal to one compare with S 15.6. Weighting each root by $u$ and summing over $k$ gives
$u(u+n)^{n-1}$ for $n>0$. Splitting into two root colours by components gives the binomial
identity of S 11.9, with constant term one at size zero. Compare
[COMB's Abel polynomial](COMB/UmbralCalculus/Abel.lean) at parameter $-1$, the parent map
with the unique paths to the roots in [COMB's graph model](COMB/Catalan/RootedForest.lean),
and the [fixed-root count](COMB/Catalan/LabelledTree.lean) `mul_natCard_isRootedForest_roots`.
Use `natCard_isRootedForest` for the sum over all root sets of given size.

**Sources.** EC2, Propositions 5.3.1–5.3.2, pp. 24–26, and Theorem 5.3.4, p. 30. Pitman,
p. 208, gives the forest volume formula. Drmota, *Handbook*, pp. 311–312, treats degree
sequences. Comtet, pp. 128–130, gives the Abel identity.

**Prior formalization.** AxiomMath [`PlantedForest.ext`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L3365), [`card_numChildren_eq`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/DegreeSequence.lean#L140) and [`sum_prod_X_pow_numChildren`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/DegreeSequence.lean#L75).

### PT · PlaneTreesAndDissections

**Scope.** For a set $S$ of allowed outdegrees, construct the plane trees and prove that there
are finitely many of each size. The vertex series satisfies $T=x\sum_{j\in S}T^j$; specialize
[COMB's weighted plane trees](COMB/Catalan/PlaneTree.lean) at the indicator of $S$. Apply formal
Lagrange inversion to count trees by type, and compare with depth-first codes. Carry binary
trees through bracketings to triangulations, then general trees to dissections, stating
whether leaves or internal nodes carry the size. Use the existing Fuss–Catalan theorem for
fixed arity.

**Check.** Binary trees with $n$ internal nodes correspond to triangulations of an
$(n+2)$-gon.

**FC · Circular decoding of plane forests.** Use BG 2.1 and 2.4 for depth-first codes and the
cycle lemma, and TM 4.2 for unique circular factorization. The letters are natural numbers.
Keep the combinatorial definitions independent of finiteness of the alphabet; that
hypothesis belongs only to unrestricted sums over all words of given length.

1. **Cuts (C445).** For a word $w$ of outdegrees, put $h(w)=\sum_{a\in w}(a-1)\in\mathbb Z$.
   A tree word has height $-1$ and nonnegative proper prefix heights. Let $B$ be the set of
   tree words, and identify the words of $B^*$ with forest codes, the empty forest included.
   Cutting at the first visits to $-1,-2,\ldots$ gives unique decoding. Prove that a cyclic
   cut producing another forest code is a tree boundary: if $uv,vu\in B^*$, then
   $u,v\in B^*$. EC2, Lemma 5.3.6, p. 32.
2. **Rotations (C446).** A **nonempty** word has a rotation in $B^*$ exactly when $h(w)<0$.
   The forward implication uses additivity of $h$; the converse uses BG's count of valid
   rotation indices. EC2, Lemma 5.3.7, p. 33, needs this qualification, since the empty word
   lies in $B^*$ and has height zero. For $[1,0,1,0]$ two valid rotation indices produce one
   distinct forest word, so keep the two counts separate.

**Sources.** EC2, Theorem 5.3.10, p. 36, and Proposition 6.2.1, p. 184. Flajolet and
Sedgewick, pp. 74–76, give tree codes. Graham, Knuth and Patashnik, pp. 360–363, give the
rotation count of S 3.5. Stanley's *Catalan Numbers* and Gessel's survey of Lagrange inversion
give further models and the coefficient formulas; Drmota, *Random Trees*†, treats simply
generated trees. Compare S 15.2–15.5 and the [COMB cycle lemma](COMB/LagrangeInversion/CycleLemma.lean),
reversing the word and negating the increments to exchange suffix and prefix conditions.

**Prior formalization.** AxiomMath [`exists_bijOn_sTrees_stepSeqs`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/PlaneSTree.lean#L203), [`ncard_polygonTriangulations`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/Dissection/Bijection.lean#L411), the [very-purity proof](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/PlaneForestWord.lean#L421) and the [qualified rotation statement](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/CycleLemma.lean#L209).

### NS · NoncommutativeRationalAndAlgebraicSeries

**Scope.** Series on words, with the product given by finite convolution over cuts. The unit
criterion, closure of rational series, and their equivalence with finite linear
representations over a finite alphabet. Proper polynomial systems with zero constant solution,
characteristic series of unambiguous languages, and the language of words equal to the
identity in a free group. Abelianization under a finite-fibre or summability condition, then
algebraicity of the sums at prescribed free reduction and of constant terms of powers of a
Laurent polynomial.

**Conventions.** Use deterministic automata, so that a word with several accepting runs is not
counted several times. Keep the [direct diagonal theorem in COMB](COMB/DFinite/Rational.lean),
valid over any field, available independently of NS.

**Sources.** EC2, Definition 6.5.1, p. 211, Theorem 6.5.7, p. 217, Definition 6.6.1, p. 219,
and Theorem 6.7.1, p. 226. Flajolet and Sedgewick, pp. 49–52, give the regular languages used
as a test. Compare the commutative diagonal with S 2.5 and Melczer, Proposition 3.7, p. 103.
Berstel and Reutenauer† is the standard text for rational series and recognizability, and
Salomaa and Soittola† for algebraic series.

**Prior formalization.** AxiomMath [`NCPowerSeries.isRational_iff_isRecognizable`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/Schutzenberger.lean#L203) and [`isAlgebraic_hsum_wordsOver`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/Diagonal.lean#L244).

## Young diagrams and tableaux

### TAI · TableauAlgorithms

**Scope.** Begin with adjacent swaps of incomparable elements in a linear extension. Define
promotion and evacuation and prove their operator identities in that generality before
specializing to standard tableaux. Identify skew tableaux with chains of diagrams. Build
standardization, reading words, Knuth equivalence, row and column insertion and Greene's
invariants on the existing insertion interface of SchurWeyl. Prove independence of the order
of slides, the growth rules and the description of evacuation by reflection. Give the
ordinary and dual matrix correspondences, with transposition exchanging the two tableaux of
the ordinary one.

**First row.** The first row of the insertion tableau is the list of least possible final
values of increasing subsequences of each length. Its length alone does not carry enough
information to update the row.

**Sources.** EC1, Theorem 3.20.1, p. 331. EC2, Theorems 7.11.5, 7.13.5 and 7.14.2, pp. 353,
363 and 367, and Appendix 1, pp. 688, 693 and 700. Aigner, pp. 367–373, especially
Theorem 8.15, p. 370, gives the matrix form. Adin and Roichman, *Handbook*, pp. 903–904 and
908–912, connect linear extensions, slides and insertion. Sagan, *The Symmetric Group*†, and
Fulton, *Young Tableaux*†, are the standard textbook treatments. S 15.2 supplies the two-row
check used in TEN.

**Prior formalization.** AxiomMath [`evacuation_evacuation_labelFn`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Promotion/PromotionEvacuation.lean#L448), [`rsk_firstRow_eq_rTerm`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Schensted.lean#L465) and [`insertWord_filter_lt`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Knuth/KnuthEquivalence.lean#L139).

### TEN · TableauEnumeration

**Scope.** Transport the descents of a permutation to its recording tableau and the inverse
descents to its insertion tableau. Count pairs of descent sets by summing products over common
shapes, and derive the double Eulerian identities with WS's conventions. Reverse Kostka
numbers, border strips and skew characters. Use rectification to count Littlewood–Richardson
coefficients, prove that the count does not depend on the chosen standard target, and compare
with intertwining numbers and Berenstein–Zelevinsky patterns. Export the counts to the
representation-theory roadmaps.

**Joint target with SymbolicMethod.** For $n\ge1$ and $1\le k\le n$: a standard tableau of
shape $(n,n)$ gives a Dyck word by recording the row of each successive entry, and its
descents are exactly the peaks. The number with $k$ descents is therefore
$\binom nk\binom n{k-1}/n$, by S 15.3 and
[`card_filter_numPeaks_eq_narayana`](COMB/Catalan/Ballot.lean). Summing over $k$ must agree
with the hook-length count.

**Sources.** EC2, Lemma 7.23.1, p. 418, Corollary 7.23.9, p. 422, and **Theorems A1.5.1 and
A1.6.4, pp. 704 and 712**. The last two locators are needed to find the AxiomMath appendix
files. Aigner, p. 361, treats Kostka numbers. Adin and Roichman, *Handbook*, pp. 951 and 954,
treat descents and slides. Propp, *Handbook*, p. 564, describes the tiling interpretation of
Littlewood–Richardson coefficients. Fulton† and Macdonald† treat the Littlewood–Richardson
rule.

**Prior formalization.** AxiomMath [`sytDescentSet_recording_eq_descentSet`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric/RSKDescent.lean#L363), [`sum_X_pow_imaj_mul_X_pow_maj`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/DoubleEulerian.lean#L386), [`lrCoeff_eq_card_jdtEquiv`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/JeuDeTaquinRule.lean#L216) and [`lrCoeff_eq_card_isBZPattern`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/BZPattern.lean#L1413).

### PP · PlanePartitions

**Scope.** A plane partition is a finitely supported antitone array on pairs of natural
numbers. Give the equivalent solid diagram and the action permuting the three axes. Prove the
trace and size products, including those for symmetric arrays, using the merge bijection and
RSK. Transport the box theorem of SymmetricFunctions (amendment 5) to these arrays:

$$
\sum_{\pi\subseteq a\times b\times c}q^{|\pi|}
=\prod_{i=1}^a\prod_{j=1}^b\frac{1-q^{i+j+c-1}}{1-q^{i+j-1}}.
$$

Include zero side lengths. Work with $q$-integers before evaluating at one, then transport
the count to lozenge tilings of a hexagon with side lengths $a,b,c,a,b,c$ in cyclic order, for
positive sides. For reverse plane partitions of fixed shape, give the hook-path bijection
itself, not only the product formula.

**Sources.** EC2, Theorems 7.20.1, 7.21.2, 7.21.7 and 7.22.1, pp. 402, 410, 413 and 416–417.
Aigner, p. 377, and Andrews, *The Theory of Partitions*, treat plane partitions. Propp,
*Handbook*, p. 545, gives the correspondence with tilings. Bressoud† places MacMahon's
formula in the context of the symmetry classes. S 10.1 and 10.5 supply the one-row tests.

**Prior formalization.** AxiomMath [`hasSum_trace_size_planePartitionsRC`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/GeneratingFunction.lean#L286), [`sum_size_subset_box`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/MacMahonBox.lean#L393) and [`weakRPPGenFun_mul_prod_one_sub_X_pow_hookLength`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/ReversePlanePartition.lean#L336).

## Companions

### DX · DifferentialPosetSeries

**Scope.** Formal operator calculus for $DU-UD=r$, its action on the all-ones function of an
$r$-differential poset, and the resulting chain and walk series summed over starting or
ending ranks. DP supplies the commutator on integer-valued functions, finiteness of ranks,
walks from the bottom to a fixed vertex, chain counts and the characteristic polynomial on two
levels (DP 1.2, 2.1–2.4 and 3.2). The milestones are in [Appendix A](#dx-milestones).

**Sources.** EC1, Definition 3.21.1, p. 334, Theorems 3.21.6–3.21.11, pp. 337–342, and
Corollary 3.21.13, p. 345. Mansour and Schork, pp. 195–196, give the normal-ordering model of
the operator identities. Fomin (1994)† develops the same theory for dual graded graphs, and
Stanley (1988)† is the original paper. S 1.3 and 1.6 cover formal differentiation and
exponentials with scalar coefficients. YP's cover count gives an independent test of the rank
sum.

**Prior formalization.** AxiomMath's [operator proof](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/UpDownOperator.lean#L538), which works in a general algebra, and its [rank calculation](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/HasseWalks.lean#L810).

### WX · WeightedWalkEnumeration

**Scope.** The walk interpretation of matrix powers for arbitrary finite families of weighted
arrows, the adjugate form and degree bound of the walk series, traces and spectra, and three
applications: permutations with restricted displacements, sums over compositions and paths
with a given step set. TM covers forbidden factors, cyclic words, clusters and free submonoids
and recalls the matrix resolvent. Use the finite-arrow convention of DM and the existing
[`ArrowWalk`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Network/Walk.lean)
on a quiver, keeping parallel arrows distinct. The milestones are in
[Appendix A](#wx-milestones).

**Small independent target.** The transfer matrix for domino tilings of a strip of two rows.
A column with no incoming domino admits a vertical domino or two outgoing horizontal ones; two
incoming horizontal dominoes allow no outgoing ones. From the empty boundary these are the
only reachable states. Recover $1/(1-x-x^2)$, including the empty strip.

**Sources.** EC1, Theorems 4.7.1–4.7.2, pp. 500–501, Corollaries 4.7.3–4.7.4, pp. 501–503,
Propositions 4.7.10 and 4.7.20, pp. 507 and 521, and EC2, Proposition 6.3.7, p. 200. Ardila,
*Handbook*, pp. 44–45, gives the matrix method, and Propp, *Handbook*, p. 548, a tiling
application. Goulden and Jackson and Flajolet and Sedgewick treat transfer matrices for words
and paths. S 4.2 gives rationality and S 10.10 the unweighted check on compositions.

**Prior formalization.** AxiomMath's [transfer-matrix module](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/TransferMatrix.lean). It imports the spectral results on differential posets, but the route proposed here needs neither DP nor DX.

---

# Part III. Reference material

## Conventions that affect reuse

- **Permutation cycles.** Mathlib's `cycleType` omits fixed points; Stanley's partition of $n$
  includes them. At C008 and C653–C655, insert $n$ minus the sum of the listed parts as the
  multiplicity of one before using the centralizer formula. The identity in degree three has
  partition $(1,1,1)$ and centralizer of order six.
- **Incidence algebra.** C167–C168 ask for equivalences over a ring, while Mathlib's inversion
  lemmas give implications. For the converse on lower ideals use SM 1.4 and TauCeti's
  `IncidenceAlgebra.sum_Iic_sum_Iic_mu_mul`. Check the order of multiplication: AxiomMath puts
  the Möbius factor on the right in C167. Its values are central, by the interval recursion
  starting from one. C166 also needs restriction to an interval before `OrderIso.mu_map`
  applies.
- **P-partitions.** SF 5.2 uses increasing maps and injective labels, strict across label
  descents. AxiomMath's `IsPOmegaPartition` (C304) uses decreasing maps and a bijective
  labelling. To convert, replace labels by ranks, pass to the opposite poset **and**
  complement the ranks. For $s<t$ the inequality $\omega(t)<\omega(s)$ then picks out exactly
  the same strict pairs. Passing to the opposite order alone exchanges the strict and weak
  cases already on a two-element chain. C797 already uses the increasing convention.
- **Series.** C309 is the recurrence with cleared denominator, without normalization. SM 2.1
  on main assumes $Q(0)=1$. Your draft adds the coefficient comparison for arbitrary $Q$,
  including $Q=0$ with zero numerator. Invert the denominator only under a unit hypothesis.
  At C554, compare the last nonzero recurrence coefficient and the index origin with
  TauCeti's `PowerSeries.isDFinite_iff_pRecursive`.
- **Words.** At C572 AxiomMath assumes a field and a finite alphabet, while the draft's NC 3.6
  asks for a commutative ring. The proof over a field therefore needs scrutiny where it solves
  a linear system. Use a unit constant matrix, and check the zero ring separately. The
  reverse implication fails over a field on an infinite alphabet: a two-state representation
  recognizes the series supported on all one-letter words, whereas a rational expression
  involves only finitely many letters (C591). EC2, Theorem 6.5.7, p. 217.
- **Tableaux.** At C717–C718, sort the multiset of index pairs of a finitely supported matrix
  into a two-line array. Identify the two row lists of TauCeti's Knuth correspondence with
  tableaux of the same shape. Column sums give the content of the insertion tableau and row
  sums that of the recording tableau. At C818 use the rational specialization of the more
  general [TauCeti hook-length theorem](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Young/HookLength/Formula.lean#L312)
  (EC2, Corollary 7.21.6, p. 412); no theorem on plane partitions is needed.
- **Reverse plane partitions.** C820–C821 give the products. The draft's PP 3.2 also asks for
  an invertible algorithm. In EC2, Theorem 7.22.1 and the construction on pp. 416–417, the
  path starts at the bottom of the leftmost occupied column and prefers a north step on
  positive equality. A path from column $b$ to row $a$ records $(a,b)$ and subtracts its hook
  length from the weight. The inverse needs a prescribed order of insertion. Adding one to
  every cell of a weak filling multiplies its series by $q^{|\lambda|}$, including for the
  empty shape.

## Revisions, provenance and licence

All library and roadmap claims refer to these revisions, as of 14 December 2026.

- [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
  and [TauCeti d91980b](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0),
  the COMB pins, on Lean 4.36.0.
- [Roadmap main 7cf6c13](https://github.com/TauCetiProject/TauCetiRoadmap/tree/7cf6c13cf0d8e939fb5261c5a546db70c459368d)
  for existing specifications. The open proposals are cited at #6060 `abb8baf`, #3550
  `a593cbb` and #3904 `f01ad0d`. Draft #6060 uses Lean 4.37.0-rc1 and TauCeti `f98bd9c`; for
  example, its Eulerian number module `Combinatorics/Enumerative/Eulerian.lean` does not exist
  at the COMB pin.
- [AxiomMath 21382f1](https://github.com/AxiomMath/EnumerativeCombinatorics/tree/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa),
  on Lean 4.33.0. Its sources are EC1 in the 2012 second edition and EC2 in the **1999 first
  edition**, both appendices included. The challenge file contains admitted statements by
  design; the register links each one to the proof of the corresponding library
  declaration. AxiomMath reports a kernel comparator check of the library against the
  challenge; this inventory does not repeat that check.

Look for a result first in Mathlib, then in TauCeti, then in the supplier's specification.
For each new target, state the mathematical result, the agreed objects and hypotheses, and
the conversion from AxiomMath's objects, and cite the proof module and declaration in a
separate provenance section. For an actual port, follow the roadmap repository's
[guidance on coordination and attribution](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/README.md#porting-existing-work).

The AxiomMath sources carry the notice “Copyright (c) 2026 Colin Defant” under the Apache 2.0
license. The declaration headers and source comments extracted into the inventory remain
under that license ([LICENSE](LICENSE)). This plan imports no proof code. AxiomMath's comments
are quoted with their first-edition locators for EC2.

## Appendix A. Companion milestones

### DX milestones

1. **Formal exponentials (C289–C291).** Let $A$ be a unital associative $\mathbb Q$-algebra,
   $D,U\in A$ and $DU-UD=r1_A$ with $r\in\mathbb Q$. In $A[[x]]$, with $x$ central, put
   $E_a(x)=\sum_{n\ge0}a^nx^n/n!$. Give its coefficient, derivative and product laws for
   commuting elements. Prove, for $g\in\mathbb Q[t]$,

   $$
   E_{U+D}=e^{rx^2/2}E_UE_D,\qquad
   E_Dg(U)=g(U+rx)E_D,\qquad
   E_DE_U=e^{rx^2}E_UE_D.
   $$

   Extend the middle identity coefficientwise in a second formal variable. The relation
   $DU^m=U^mD+mrU^{m-1}$ for $m\ge1$ fixes the sign. Only the formal variable and scalars
   commute with every coefficient. EC1, Theorem 3.21.6, pp. 337–338.

2. **The all-ones function (C297–C299).** Let $P$ be an $r$-differential poset with $r\ge1$,
   a least element, finite principal ideals and grading starting at zero. On functions
   $P\to\mathbb Q$, let $U$ sum over lower covers and $D$ over upper covers. Prove that both
   sums are finite, and transport DP's commutator by the same finite coefficient calculation.
   The constant function $\mathbf1$ belongs to this space even when $P$ is infinite. Define the
   action of each coefficient and prove

   $$
   E_D\mathbf1=e^{rx+rx^2/2}E_U\mathbf1,\qquad
   E_{U+D}\mathbf1=e^{rx+rx^2}E_{2U}\mathbf1,\qquad
   E_DE_U\mathbf1=e^{rx+3rx^2/2}E_{2U}\mathbf1.
   $$

   The first-order check is $D\mathbf1=U\mathbf1+r\mathbf1$. EC1, Theorem 3.21.9, p. 340.

3. **Counts from the bottom (C300–C301).** Let $a_{n,k}$ count saturated upward chains of $k$
   steps starting anywhere at rank $n$, and $b_k$ all Hasse walks of $k$ steps starting at the
   minimum. Evaluate the first two identities of milestone 2 at the minimum. The exponential
   generating functions of $a_{0,k}$ and $b_k$ are $e^{rx+rx^2/2}$ and $e^{rx+rx^2}$. Relate
   the first to the finite sum in DP 2.4. At length two the counts are $r^2+r$ and $r^2+2r$.
   EC1, Theorem 3.21.10, p. 340.

4. **Rank sums and traces (C302 and C293).** Write $p_n=|P_n|$, $p_{-1}=0$ and
   $F(q)=\sum_{n\ge0}p_nq^n$. In $\mathbb Q[[q]][[x]]$ prove

   $$
   \sum_{n,k\ge0}a_{n,k}\,q^n\frac{x^k}{k!}
   =F(q)\exp\Bigl(\frac{rx}{1-q}+\frac{rx^2}{2(1-q^2)}\Bigr).
   $$

   At $x=0$ this recovers $F$, and at $q=0$ the first series of milestone 3. Independently,
   use DP 3.2 to count closed walks of length $2m$ in the subgraph on ranks $j-1$ and $j$
   that start on the upper level, summed over starting vertices. For $j,m\ge1$ the count is
   $\sum_{s=1}^j(p_{j-s}-p_{j-s-1})(rs)^m$. The two diagonal blocks of the even power have
   equal trace by cyclicity, and the full trace counts both starting levels. For $m=0$ use
   $p_j$ directly. EC1, Theorem 3.21.11, p. 342, and Corollary 3.21.13, p. 345.

### WX milestones

1. **Walks and cofactors (C395–C397).** With finitely many vertices and arrows, and weights in
   a commutative semiring, let $A_{ij}$ be the sum of the weights of the arrows from $i$ to
   $j$, and let the weight of a walk be the product along it. Prove that $(A^n)_{ij}$ is the
   sum over walks of length $n$ from $i$ to $j$, including the empty walk when $i=j$. Over a
   commutative ring put $Q=\det(I-xA)$ and $W_{ij}=\sum_n(A^n)_{ij}x^n$, and prove
   $QW_{ij}=\operatorname{adj}(I-xA)_{ij}$ using
   [`Matrix.coeff_adjugate_one_sub_X_smul_apply`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/LinearAlgebra/Matrix/Charpoly/Reverse.lean#L127).
   Over a nontrivial ring on $d$ vertices, bound the degree of the numerator by $d-1$ when
   $i$ and $j$ exist, and
   prove $\deg Q=d-\operatorname{mult}_0(\chi_A)$. Use the degree before cancellation. EC1,
   Theorems 4.7.1–4.7.2, pp. 500–501.

2. **Trace and spectrum (C398–C401).** Sum over equal endpoints. For the series $C$ of closed
   walks of **positive** length, prove $QC=-xQ'$ by multiplying
   [`Matrix.mk_trace_pow_succ_mul_charpolyRev`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/LinearAlgebra/Matrix/Charpoly/Zeta.lean#L79)
   by $x$; this accounts for C398. For a real symmetric matrix, use Mathlib's spectral theorem
   (C401) to derive $(A^n)_{ij}=\sum_kU_{ik}\lambda_k^nU_{jk}$ for an orthogonal
   diagonalization and every $n\ge0$; at $n=0$ the sum is $\delta_{ij}$. EC1,
   Corollaries 4.7.3–4.7.4, pp. 501–503.

3. **Displacement sets (C404–C405).** For a finite $S\subset\mathbb Z$, count permutations of
   $n$ positions with $\pi(i)-i\in S$. Prove that their ordinary series is rational over
   $\mathbb Q$, including the one empty permutation. For congruence modulo $n>0$, construct
   a polynomial $Q$ with $Q(0)=1$ such that the counts agree eventually with the coefficients
   of $-xQ'/Q$. Use overlapping windows of offsets, with injectivity of the shifted positions
   as the local test. If $K>0$ bounds the pairwise differences in $S$, the cyclic
   construction works for $n>K$. For $S=\{-1,0,1\}$ the true counts at $n=1,2$ are $1$ and
   $2$, while the window trace gives $3$ and $5$, so the exceptional prefix matters. EC1,
   Proposition 4.7.10, p. 507.
   [AxiomMath's window construction and small cases](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/BandPermutation.lean#L813).

4. **Sums over compositions (C413–C414).** For $k\ge2$ and $F_i(x)=\sum_{m\ge1}f_i(m)x^m$, sum
   over the compositions $(n_1,\ldots,n_{s+k-1})$ of each positive $n$, with $s\ge0$, weighting
   each by $\prod_{j=1}^s\sum_{i=1}^kf_i(n_{j+i-1})$, and call the series $F$. Index $A$ by
   binary strings of length $k-1$. The transition $v\to w$ is forbidden if $v_{i+1}=1$ and
   $w_i=0$ for some $1\le i\le k-2$. Otherwise its entry is the Hadamard product of those
   $F_i$ with $v_{k-i+1}=0$ and $w_{k-i}=1$, where $v_k=0$ and $w_0=1$; the empty Hadamard
   product is $x/(1-x)$. Prove over a commutative ring

   $$
   F\det(I-A)=\operatorname{adj}(I-A)_{(1,\ldots,1),(0,\ldots,0)}.
   $$

   Each entry of $A$ has constant term zero, so only walks of length at most $n$ contribute
   in degree $n$, which justifies setting the walk marker to one. Over a field, apply HD 2.2
   to prove rationality for rational inputs. Include $k=1$ through $F=F_1/(1-F_1)$, and $k=0$
   through the zero series of positive degree for AxiomMath's empty family. **Check:** with
   every $f_i=1/k$ over $\mathbb Q$, the series counts compositions with at least $k-1$ parts,
   $F=(x/(1-x))^{k-1}/(1-x/(1-x))$. EC1, Proposition 4.7.20, p. 521.
   [AxiomMath's determinant proof](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/CompositionSum.lean#L494).

5. **Step sets (C551–C552 and C590).** For $S\subseteq\mathbb N^2$, possibly infinite, fix the
   endpoint and the length first; all steps then lie in the finite rectangle bounded by the
   endpoint. Summing over lengths gives $(1-z\sum_{(i,j)\in S}s^it^j)^{-1}$. Dropping $z$ is
   justified when $(0,0)\notin S$, since the length is then at most the sum of the endpoint
   coordinates. This is the one-state case with a formal sum of edge weights. EC2,
   Proposition 6.3.7, p. 200. AxiomMath [`setOf_paths_finite`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/LatticePath/StepSetPath.lean#L35) and [`pathTotalGF_mul_one_sub`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/LatticePath/StepSetPath.lean#L332).

## Appendix B. Statement register

Every AxiomMath challenge statement appears once, under its proposed owner. Each line gives
the C-numbers, linked to AxiomMath's proof of the first declaration in each range; the
comparison specification in the draft, an existing roadmap or a library; and a short
description of the route. Comparison codes are those of the glossary at the start of this
letter. DX, WX and FC refer to the milestones above. The number after each heading is the
count of challenge statements.

The data is in [Stanley-inventory-revised.json](Stanley-inventory-revised.json). Use
`proposal_code` and `proposed_owner` for the proposed division, and `proposal_section` for the
three amendments. The fields `code`, `destination`, `section_or_lemma`, `source_status` and
`references` describe the comparison, and `source_summary` preserves AxiomMath's wording and
first-edition locators. `proposal_roadmaps` lists each roadmap's group, origin in the draft
and sources. For example, the forest targets and their proofs are listed by

```sh
jq -r '.records[] | select(.proposal_section == "FR") |
  [.id, .axiom_declaration, .proof] | @tsv' Stanley-inventory-revised.json
```

### Counting

#### WS · WordAndPermutationStatistics (33)

- [C006–007](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/CycleIndicator.lean#L452) · [PS 1.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L310) · Fundamental words and records
- [C012–013](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/StirlingFirst.lean#L347) · [PS 1.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L310) · Code zeros and records via the cycle count
- [C014](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/Inversion.lean#L127) · [PS 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L257) · Inversion tables
- [C016](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/Inversion.lean#L142) · [PS 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L257) · Inverse permutation and inversion count
- [C017](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/DescentSet.lean#L433) · [PS 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L361) · Descent containment
- [C018–019](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/EulerianNumber.lean#L171) · [PS 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L404) · Strict and weak excedances
- [C021](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/EulerianNumber.lean#L343) · [PS 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L404) · Eulerian generating series
- [C022–026](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/MajorIndex.lean#L640) · [PS 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L445) · Major index and joint distributions
- [C027–031](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L29) · [PS 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L480) · Compatible functions and specialization
- [C032](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/PatternAvoidance.lean#L1159) · [PS 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L589) · Inversions on avoiding permutations
- [C033–035](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/IncreasingTree.lean#L430) · [PS 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L528) · Increasing binary trees
- [C036–038](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/IncreasingTree.lean#L705) · [PS 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L563) · Increasing rooted trees
- [C040–044](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/FlipEquivalence.lean#L558) · [PS 4.1-4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L633) · Flip classes and permutation cd-index
- [C045](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/QBinomial.lean#L530) · [PS 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L720) · Inversions of multiset words

#### YP · PartitionProductsAndShapes (10)

- [C001–002](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L482) · [PS 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L765) · Conjugate partitions and column counts
- [C048–051](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/Restricted.lean#L225) · [PS 5.2-5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L765) · Multiplicity restrictions and conjugation
- [C054](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/DurfeeSquare.lean#L723) · [PS 5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L798) · Two-variable Durfee square identity
- [C101–103](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/UnimodalSequence.lean#L299) · [SR 4.1-4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SieveMethodsAndRookTheory/README.md#L614) · Unimodal sequences and V-partitions

#### FF · MatricesOverFiniteFields (14)

- [C046](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/SubspaceCount.lean#L115) · [FF 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/MatricesOverFiniteFields/README.md#L110) · Gaussian subspace counts
- [C074–075](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/OrbitType.lean#L799) · [FF 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/MatricesOverFiniteFields/README.md#L348) · Similarity classes and their series
- [C076](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/CycleIndicator.lean#L681) · [FF 3.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/MatricesOverFiniteFields/README.md#L491) · Matrix cycle index
- [C077](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/CycleIndicator.lean#L741) · [FF 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/MatricesOverFiniteFields/README.md#L464) · Scalar primary type
- [C078](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/Diagonalizable.lean#L292) · [FF 3.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/MatricesOverFiniteFields/README.md#L519) · Diagonalizable endomorphisms
- [C079](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/CentralizerCount.lean#L53) · [FF 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/MatricesOverFiniteFields/README.md#L464) · Primary centralizers
- [C080](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/CentralizerCount.lean#L218) · [FF 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/MatricesOverFiniteFields/README.md#L421) · Hall identity
- [C081–083](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/CentralizerCount.lean#L288) · [FF 3.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/MatricesOverFiniteFields/README.md#L538) · Specializations and nilpotents
- [C084](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/BruhatDecomposition.lean#L477) · [FF 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/MatricesOverFiniteFields/README.md#L138) · Complete flags
- [C085–086](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/GeneralLinearGroup.lean#L125) · [FF 1.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/MatricesOverFiniteFields/README.md#L250) · Trace zero counts

#### SR · SieveMethodsAndRookTheory (17)

- [C088](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/Basic.lean#L315) · [SR 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SieveMethodsAndRookTheory/README.md#L170) · Symmetric sieve
- [C089](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/Determinant.lean#L168) · [SR 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SieveMethodsAndRookTheory/README.md#L212) · Hessenberg determinant
- [C090–091](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/RookPolynomial.lean#L313) · [SR 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SieveMethodsAndRookTheory/README.md#L451) · Hit polynomial
- [C092–095](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/Menage.lean#L436) · [SR 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SieveMethodsAndRookTheory/README.md#L478) · Circular exclusions and ménage
- [C096–097](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/FerrersBoard.lean#L231) · [SR 3.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SieveMethodsAndRookTheory/README.md#L519) · Ferrers factorization
- [C098–100](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/FerrersBoard.lean#L317) · [SR 3.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SieveMethodsAndRookTheory/README.md#L567) · Rook equivalence
- [C104–105](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/SignReversingInvolution.lean#L186) · [SR 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SieveMethodsAndRookTheory/README.md#L319) · Cancellation
- [C106–107](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/InvolutionPrinciple.lean#L138) · [SR 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SieveMethodsAndRookTheory/README.md#L362) · Involution principle

### Order and geometry

#### GL · GradedPosetsAndGeometricLattices (38)

- [C109–113](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L1259) · [GP 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L381) · Span closure on a vector configuration
- [C125–129](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Basic.lean#L135) · [GP 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L100) · Covers and rank
- [C130](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/OrderIdeal.lean#L59) · [GP 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L412) · Antichains and ideals
- [C131–132](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/RankExamples.lean#L351) · [GP 1.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L239) · Rank as dimension
- [C133](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Graded.lean#L534) · [GP 1.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L264) · Product grading
- [C134](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Lattice/Flats.lean#L244) · [GP 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L381) · Geometric lattice of flats
- [C135–141](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Lattice/Basic.lean#L374) · [GP 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L295) · Lattice and modularity criteria
- [C142](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Lattice/Basic.lean#L710) · [GP 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L324) · Relative complements
- [C143](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Lattice/Basic.lean#L756) · [GP 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L295) · Modular subspace lattice
- [C144–150](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Lattice/Distributive.lean#L57) · [GP 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L412) · Distributive representation including finitary ideals
- [C151–153](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Lattice/Distributive.lean#L223) · [GP 1.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L239) · Covers of ideals
- [C154–157](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/LinearExtension.lean#L130) · [GP 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L439) · Chains and order maps

#### IB · IncidenceAlgebrasAndBinomialPosets (48)

- [C121](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L2098) · [PB 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L457) · Finite intervals of the infinite subspace example
- [C122–124](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L2132) · [PB 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L423) · Rank-selected intervals
- [C158–160](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/Basic.lean#L125) · [GP 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L468) · Units and interval transport
- [C161–165](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/Basic.lean#L343) · [GP 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L493) · Incidence powers and chain counts
- [C170–171](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/MoebiusComputation.lean#L137) · [GP 4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L516) · Boolean intervals
- [C173–174](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/OrderComplex.lean#L71) · [GP 4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L516) · Alternating chain counts
- [C175](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/OrderComplex.lean#L288) · [GP 4.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L540) · Order complex
- [C176](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/MoebiusAlgebra.lean#L180) · [GP 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L591) · Möbius algebra
- [C178–179](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/MoebiusAlgebra.lean#L309) · [GP 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L613) · Crosscut formulas
- [C203–209](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/ZetaPolynomial.lean#L332) · [PB 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L117) · Zeta polynomial beyond bounded intervals
- [C214](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/ZetaPolynomial.lean#L701) · [PB 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L117) · Boolean example
- [C258–263](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/BinomialPoset.lean#L175) · [PB 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L423) · Binomial intervals and factorial functions
- [C264](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/BinomialPoset.lean#L741) · [PB 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L457) · Veronese construction
- [C265–269](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/BinomialPoset.lean#L849) · [PB 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L492) · Reduced incidence algebra
- [C270–271](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/BinomialPoset.lean#L1089) · [PB 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L457) · Subspace example
- [C272–275](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/RankSelectedMoebius.lean#L294) · [PB 3.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L552) · Periodic descents and rank selection
- [C305](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L64) · [PB 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L423) · Binomial predicate
- [C307](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L57) · [GP 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L591) · Möbius algebra carrier

#### LB · LabelledPosetsAndRankSelection (30)

- [C215–218](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/RankSelection.lean#L126) · [PB 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L170) · Flag transforms using EulerianPosetsAndCdIndex
- [C219–220](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/RankSelection.lean#L453) · [PB 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L207) · Linear extension words
- [C221](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/RankSelection.lean#L728) · [PB 1.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L235) · Subspace flags
- [C226–229](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/GeneratingFunction.lean#L303) · [PB 2.1-2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L268) · Compatible cones and specializations
- [C230–239](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/NaturalLabeling.lean#L168) · [PB 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L375) · Natural labels and chain criteria
- [C240–243](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/Reciprocity.lean#L193) · [PB 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L337) · Complementary labelling reciprocity
- [C244–245](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/Reciprocity.lean#L684) · [PB 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L337) · Polynomial series under inversion
- [C246](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/Reciprocity.lean#L794) · [PB 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L337) · Order polynomial reciprocity
- [C304](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L49) · [PB 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L268) · Transport decreasing maps by reversing both order and labels
- [C797](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/SkewSchurFundamental.lean#L92) · [SF 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L962) · Increasing partitions

#### LE · LatticePointEnumeration (63)

- [C332–334](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/SolutionMonoid.lean#L133) · [QE 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L500) · Slack variables and cones
- [C335](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/PointedCone.lean#L902) · [QE 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L427) · Triangulation
- [C336–339](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/TriangulationPoset.lean#L495) · [QE 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L460) · Face intervals and boundary
- [C340–344](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/TriangulationDecomposition.lean#L142) · [QE 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L535) · Decomposition into lattice points
- [C345–353](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/SimplicialMonoid.lean#L78) · [QE 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L566) · Fundamental parallelepipeds
- [C354–358](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/SimplicialMonoid.lean#L785) · [QE 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L608) · Completely fundamental generators
- [C359–364](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/CompletelyFundamental.lean#L699) · [QE 6.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L655) · Rational presentations and reciprocity
- [C365–370](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/SolutionReciprocity.lean#L322) · [QE 6.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L680) · Positive grading and specialization
- [C371–372](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/MagicSquare.lean#L232) · [QE 8.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L901) · Ordinary and symmetric Birkhoff vertices
- [C373–378](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/BirkhoffPolytope.lean#L1002) · [QE 8.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L925) · Magic counts
- [C379–381](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/RationalPolytope.lean#L644) · [QE 7.1-7.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L720) · Homogenization
- [C382–387](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/EhrhartQuasipolynomial.lean#L62) · [QE 7.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L801) · Ehrhart reciprocity and poles
- [C388–394](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/EhrhartQuasipolynomial.lean#L226) · [QE 7.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L833) · Lattice chart and leading coefficient

### Composition, trees and words

#### EX · ExponentialStructuresAndPartitionLattice (28)

- [C424](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/PartitionLatticeInterval.lean#L297) · [ES 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L98) · Upper intervals of partitions
- [C425–428](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/MultiplicativeFunction.lean#L267) · [ES 2.1-2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L204) · Multiplicative incidence functions and composition
- [C449–451](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PowerSeries/CompositionalInverse.lean#L109) · [ES 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L250) · Composition inverse laws
- [C456](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L90) · [ES 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L456) · Exponential structure axioms
- [C457–459](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/RPartition.lean#L549) · [ES 4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L549) · Matched partitions
- [C460–462](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/ExponentialStructureFormula.lean#L128) · [ES 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L514) · Denominator series
- [C463–466](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/LineSumIrreducible.lean#L365) · [ES 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L633) · Irreducible matrices with given margins
- [C467–469](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/LineSumTwo.lean#L340) · [ES 5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L665) · Line sum two
- [C488–489](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/MultiplicativeFunction.lean#L594) · [ES 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L204) · Multiplicative examples
- [C492–495](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/ExponentialStructure.lean#L424) · [ES 1.3-4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L169) · Existence of types and interval factors

#### PT · PlaneTreesAndDissections (15)

- [C445–446](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/PlaneForestWord.lean#L421) · [FC 1-2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/BienaymeGaltonWatsonTrees/README.md#L310) · Very purity of the tree code and rotations of nonempty forest words
- [C534–537](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/PlaneSTree.lean#L203) · [NC 1.1-1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L117) · Degree sets and bracketings
- [C538](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/Dissection/Bijection.lean#L344) · [NC 1.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L239) · Dissections
- [C541–545](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/Catalan.lean#L428) · [NC 1.1-1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L117) · Binary trees and Catalan models
- [C546](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/Dissection/Bijection.lean#L411) · [NC 1.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L239) · Polygon triangulations
- [C547](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/PlaneSTreeGF.lean#L398) · [NC 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L195) · Bivariate tree series
- [C586](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/PlaneSTree.lean#L319) · [NC 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L117) · Finiteness of each size

#### NS · NoncommutativeRationalAndAlgebraicSeries (47)

- [C499–514](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L3938) · [NC 3.1-3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L331) · Word cuts and convolution ring laws
- [C532–533](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/EvalOne.lean#L830) · [NC 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L705) · Specialization with summable fibers
- [C564–565](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L123) · [NC 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L331) · Units in the word series ring
- [C566](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L128) · [NC 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L358) · Polynomial support
- [C567–568](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L134) · [NC 3.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L417) · Rational closure
- [C569](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L143) · [NC 3.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L446) · Recognizability
- [C570–573](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/Schutzenberger.lean#L51) · [NC 3.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L486) · Schützenberger and the unrestricted forward direction
- [C574–575](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L151) · [NC 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L539) · Proper systems
- [C576–577](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L159) · [NC 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L566) · Characteristic series of languages
- [C578](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/FreeGroupIdentitySeries.lean#L377) · [NC 4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L596) · Free group identity
- [C579–580](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/Jacobian.lean#L119) · [NC 4.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L622) · Nonsingular Jacobian
- [C581](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/Jacobian.lean#L361) · [NC 4.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L662) · Abelianization
- [C582](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/Hadamard.lean#L446) · [NC 4.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L683) · Hadamard closure
- [C583](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/Diagonal.lean#L244) · [NC 5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L755) · Noncommutative diagonal
- [C584–585](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/LaurentPolynomialPowers.lean#L249) · [NC 5.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L774) · Constant terms of powers and rational diagonal representation
- [C591](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/Schutzenberger.lean#L234) · [NC 3.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L486) · Infinite alphabet obstruction
- [C592](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/ProperSystem.lean#L213) · [NC 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L566) · Constants
- [C593](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/Diagonal.lean#L46) · [NC 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L734) · Laurent specialization
- [C594](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/FreeGroupIdentitySeries.lean#L442) · [NC 4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L596) · Identity language
- [C595–596](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/Jacobian.lean#L312) · [NC 4.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L622) · Fraction field transport
- [C598](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/EvalOne.lean#L862) · [NC 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L705) · Specialization witness

### Young diagrams and tableaux

#### TAI · TableauAlgorithms (80)

- [C276–279](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Promotion/PromotionEvacuation.lean#L176) · [PB 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L605) · Operator words
- [C280–282](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Promotion/PromotionEvacuation.lean#L448) · [PB 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L635) · Promotion and evacuation
- [C602](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L5886) · [TB 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L307) · Finite skew standard tableaux
- [C702–705](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/StandardTableauCount.lean#L414) · [TB 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L307) · Chains, extensions and lattice words
- [C729–734](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/InversionPoset.lean#L814) · [TB 4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L639) · Inversion poset and growth
- [C736–737](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/RSK/Symmetry.lean#L235) · [TB 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L582) · Symmetric matrices
- [C739–740](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/RSK/Symmetry.lean#L85) · [TB 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L582) · Involutions
- [C741–742](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/DualRSK.lean#L52) · [TB 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L609) · Dual insertion
- [C835](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Schensted.lean#L465) · [TB 4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L639) · First-row entries via inversion layers and minimal final values
- [C839–845](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/RowColumnInsertion.lean#L820) · [TB 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L209) · Column insertion, reversal and dual Greene
- [C855](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/SkewSchurFundamental.lean#L231) · [TB 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L307) · Skew existence
- [C861–865](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L6466) · [TB 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L175) · Standardization keys
- [C866–867](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Knuth/GreeneInvariants.lean#L189) · [TB 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L209) · Shape and subsequence unions
- [C868–873](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L211) · [TB 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L111) · Knuth classes and reading words
- [C874–879](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Knuth/KnuthEquivalence.lean#L177) · [TB 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L209) · Greene invariance
- [C880–890](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Knuth/KnuthEquivalence.lean#L139) · [TB 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L260) · Slides and rectification using SchurWeyl 7.1
- [C891–894](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/SlideSequence.lean#L274) · [TB 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L342) · Growth diagrams
- [C895–898](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Evacuation/PosetEvacuation.lean#L648) · [TB 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L382) · Evacuation and reflection using SchurWeyl 7.2
- [C942–943](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L226) · [TB 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L260) · Corner and slide relations
- [C944](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L242) · [TB 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L382) · Evacuation operator
- [C945](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L253) · [TB 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L175) · Standardization
- [C947–949](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Knuth/KnuthEquivalence.lean#L64) · [TB 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L111) · Reading and Knuth moves
- [C950](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/DiagramChain.lean#L110) · [TB 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L342) · Slide sequences
- [C951](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Evacuation/DeltaOperator.lean#L267) · [TB 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L382) · Evacuation entries

#### TEN · TableauEnumeration (33)

- [C706](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Schur/Kostka.lean#L127) · [TB 5.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L774) · Reverse Kostka numbers
- [C768](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/BorderStrip.lean#L306) · [TB 5.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L799) · Border strips
- [C771–773](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/PowerSumExpansion.lean#L167) · [TB 5.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L799) · Skew character expansion
- [C776–777](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/Staircase.lean#L184) · [TB 5.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L799) · Staircase and identity cycle type
- [C802](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric/PrincipalSpecialization.lean#L282) · [TB 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L722) · Skew descent sets
- [C822–825](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric/RSKDescent.lean#L363) · [TB 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L688) · Recording and insertion descents
- [C826–831](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric/BorderStripSchur.lean#L750) · [TB 5.1-5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L688) · Ribbon and paired descent sets
- [C832–834](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/DoubleEulerian.lean#L386) · [TB 5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L748) · Double Eulerian identities
- [C846](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Schensted.lean#L829) · [TB 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L688) · Joint shape and descent statistics
- [C856–858](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric/BorderStripSchur.lean#L264) · [TB 5.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L799) · Border-strip coordinates
- [C899](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/JeuDeTaquinRule.lean#L216) · [TB 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L417) · Rectification form of Littlewood–Richardson
- [C901–902](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/LRTableauCount.lean#L117) · [TB 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L417) · Standardization and restriction
- [C903–904](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/IntertwiningBijection.lean#L583) · [TB 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L468) · Intertwining counts
- [C905](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/BZPattern.lean#L1413) · [TB 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L516) · Berenstein–Zelevinsky patterns
- [C946](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L264) · [TB 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L516) · Pattern predicate
- [C952](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/Standardization.lean#L222) · [TB 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L417) · Restriction and reading

#### PP · PlanePartitions (7)

- [C806–808](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/GeneratingFunction.lean#L286) · [PP 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PlanePartitions/README.md#L279) · Trace and weight
- [C809–810](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/GeneratingFunction.lean#L696) · [PP 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PlanePartitions/README.md#L335) · Symmetric plane partitions
- [C820–821](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/ReversePlanePartition.lean#L336) · [PP 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PlanePartitions/README.md#L471) · Weak and positive reverse fillings

### Companions

#### DX · DifferentialPosetSeries (10)

- [C289–291](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/UpDownOperator.lean#L538) · [DX 1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/a593cbb409d26bcbe602f9b566a1f74115684c91/TauCetiRoadmap/DifferentialPosets/README.md#L91) · Normal ordering over a rational algebra
- [C293](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/Spectrum.lean#L682) · [DX 4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/a593cbb409d26bcbe602f9b566a1f74115684c91/TauCetiRoadmap/DifferentialPosets/README.md#L91) · Upper-level trace for positive even powers
- [C297–299](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/HasseWalks.lean#L533) · [DX 2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/a593cbb409d26bcbe602f9b566a1f74115684c91/TauCetiRoadmap/DifferentialPosets/README.md#L91) · Exponential action on the all-ones vector
- [C300](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/HasseWalks.lean#L671) · [DX 3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/a593cbb409d26bcbe602f9b566a1f74115684c91/TauCetiRoadmap/DifferentialPosets/README.md#L91) · Convert the chain count of DifferentialPosets 2.4 to an EGF
- [C301](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/HasseWalks.lean#L683) · [DX 3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/a593cbb409d26bcbe602f9b566a1f74115684c91/TauCetiRoadmap/DifferentialPosets/README.md#L91) · All walks from the minimum
- [C302](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/HasseWalks.lean#L810) · [DX 4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/a593cbb409d26bcbe602f9b566a1f74115684c91/TauCetiRoadmap/DifferentialPosets/README.md#L91) · Bivariate chain enumerator

#### WX · WeightedWalkEnumeration (12)

- [C395–397](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/TransferMatrix.lean#L60) · [WX 1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/f01ad0d9bdc155fa0078be2997b28bf978499044/TauCetiRoadmap/TransferMatrixMethod/README.md#L69) · Weighted walks and resolvents
- [C399–400](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/TransferMatrix.lean#L390) · [WX 2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/f01ad0d9bdc155fa0078be2997b28bf978499044/TauCetiRoadmap/TransferMatrixMethod/README.md#L69) · Entrywise power formulas
- [C404–405](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/BandPermutation.lean#L832) · [WX 3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/f01ad0d9bdc155fa0078be2997b28bf978499044/TauCetiRoadmap/TransferMatrixMethod/README.md#L69) · Bounded displacements
- [C413–414](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/CompositionSum.lean#L494) · [WX 4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/f01ad0d9bdc155fa0078be2997b28bf978499044/TauCetiRoadmap/TransferMatrixMethod/README.md#L69) · Window weights on compositions
- [C551–552](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/LatticePath/StepSetPath.lean#L300) · [NC 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L295) · Step-set path series
- [C590](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/LatticePath/StepSetPath.lean#L35) · [NC 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L295) · Finite fibers for allowed steps

### Amendments and existing roadmaps

#### ST · StirlingLahAndBellNumbers (17)

Amendment FD (10):

- [C005](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/LatticePath/UnitStep.lean#L84) · [PS 0.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L185) · Unit paths with prescribed content
- [C064–072](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Counting/TwelvefoldWay.lean#L142) · [PS 6.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L849) · Orbits under relabelling balls and boxes

Other results (7):

- [C010–011](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/StirlingFirst.lean#L266) · [ST 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/StirlingLahAndBellNumbers/README.md#L270) · Cycles and the rising factorial
- [C020](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/EulerianNumber.lean#L200) · [ST 4.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/StirlingLahAndBellNumbers/README.md#L471) · Check the shift and the constant term at degree zero
- [C057–058](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Counting/SetPartition.lean#L841) · [ST 1.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/StirlingLahAndBellNumbers/README.md#L172) · Stirling inversion
- [C061](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Counting/FiniteDifference.lean#L213) · [ST 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/StirlingLahAndBellNumbers/README.md#L320) · Finite differences of powers via surjections
- [C063](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Counting/SetPartition.lean#L740) · [ST 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/StirlingLahAndBellNumbers/README.md#L320) · Surjections

#### SM · SymbolicMethodAndCombinatorialClasses (27)

Amendment RQ (16):

- [C059](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Counting/FiniteDifference.lean#L167) · [PS 6.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L884) · Vanishing iterated differences on all integers
- [C308](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L2699) · [QE 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L108) · Inversion in rational functions
- [C312–313](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/MinimalRecurrence.lean#L293) · [QE 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L218) · Minimal recurrence
- [C314–317](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/ExceptionalSet.lean#L93) · [QE 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L218) · Exceptional polynomial part
- [C318–321](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/Reciprocity.lean#L198) · [QE 1.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L258) · Expansions at zero and infinity
- [C328–331](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/Quasipolynomial.lean#L239) · [QE 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L342) · Period and roots of unity

Other results (11):

- [C003–004](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PowerSeries/Basic.lean#L227) · [PS 0.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L135) · Coefficientwise convergence with discrete coefficients
- [C087](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/Basic.lean#L98) · [SM 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymbolicMethodAndCombinatorialClasses/README.md#L89) · Superset inversion
- [C309](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/Basic.lean#L225) · [SM 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymbolicMethodAndCombinatorialClasses/README.md#L234) · Extend the normalized recurrence to arbitrary constant term
- [C310–311](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/ExpPolySum.lean#L164) · [SM 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymbolicMethodAndCombinatorialClasses/README.md#L272) · Exponential polynomial representation and uniqueness
- [C326–327](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/PolynomialFunction.lean#L164) · [SM 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymbolicMethodAndCombinatorialClasses/README.md#L288) · Polynomial sequences
- [C416–417](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/OrderedPartitionSum.lean#L54) · [SM 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymbolicMethodAndCombinatorialClasses/README.md#L111) · Subset convolution and finite products
- [C418](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/CompositionalFormula.lean#L336) · [SM 4.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymbolicMethodAndCombinatorialClasses/README.md#L622) · Composition with unrestricted outer constant

#### LI · FormalLagrangeInversion (20)

Amendment FR (8):

- [C415](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L3365) · [ES 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L316) · Parent map extensionality
- [C433–435](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/RootedTreeEGF.lean#L133) · [ES 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L415) · Identify rooted tree EGF with the tree function
- [C441](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/PlantedForestCount.lean#L109) · [ES 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L316) · Adjoin one root
- [C442–444](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/DegreeSequence.lean#L140) · [ES 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L369) · Degree enumerator

Other results (12):

- [C436–439](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/PlantedForestCount.lean#L39) · [LI 7.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/FormalLagrangeInversion/README.md#L798) · Prescribed roots then choose the root set
- [C452–453](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PowerSeries/LagrangeInversion.lean#L70) · [LI 4.1-4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/FormalLagrangeInversion/README.md#L324) · Ordinary inversion
- [C454–455](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PowerSeries/LagrangeInversion.lean#L149) · [LI 4.5-4.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/FormalLagrangeInversion/README.md#L452) · Laurent inversion
- [C490](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PowerSeries/LagrangeInversion.lean#L110) · [LI 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/FormalLagrangeInversion/README.md#L324) · Solution operator
- [C491](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PowerSeries/CompositionalInverse.lean#L101) · [LI 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/FormalLagrangeInversion/README.md#L359) · Inverse substitution
- [C539–540](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/PlaneSTree.lean#L335) · [LI 7.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/FormalLagrangeInversion/README.md#L722) · Match full arity trees with Fuss–Catalan coefficients using NC 1.1

#### HD · HadamardProductsAndDFiniteSeries (29)

- [C322–324](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/Hadamard.lean#L42) · [HD 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L199) · Rational series operations
- [C325](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/Hadamard.lean#L259) · [HD 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L236) · Rational Hadamard product
- [C517–521](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/Basic.lean#L41) · [HD 3.1-3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L308) · Algebraic degree and fraction field
- [C530](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/Hadamard.lean#L484) · [HD 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L360) · Rational times algebraic
- [C531](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/Hadamard.lean#L364) · [HD 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L367) · Derivative in the simple extension
- [C548](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/RationalMvSeries.lean#L122) · [HD 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L153) · Coefficient of a diagonal
- [C549](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/RationalMvSeries.lean#L91) · [HD 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L255) · Unit denominator
- [C550](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/Diagonal.lean#L118) · [HD 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L391) · Algebraicity over any field
- [C553](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/DFinite.lean#L225) · [HD 5.2-5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L603) · Differential criteria
- [C555](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/DFinite.lean#L553) · [HD 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L459) · Finite modification
- [C556–558](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/DFiniteOfAlgebraic.lean#L579) · [HD 6.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L635) · Order bounds from algebraic degree
- [C559–560](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/DFinite.lean#L589) · [HD 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L547) · Linear and product closure
- [C561](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/DFiniteOfAlgebraic.lean#L822) · [HD 6.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L671) · Algebraic substitution
- [C562–563](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/PRecursiveProduct.lean#L284) · [HD 6.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L614) · P-recursive product and D-finite Hadamard product
- [C588–589](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/Diagonal.lean#L107) · [HD 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L391) · Central binomial test
- [C597](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/Basic.lean#L87) · [HD 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L295) · Constant test
- [C600](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/DFinite.lean#L643) · [HD 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L459) · Zero recurrence
- [C601](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/DFiniteOfAlgebraic.lean#L870) · [HD 6.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L671) · Identity substitution

#### SF · SymmetricFunctions (131)

- [C225](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/GeneratingFunction.lean#L47) · [SF 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L962) · Reverse both order and labels to preserve strict pairs
- [C608–609](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/Dominance.lean#L186) · [SF 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L173) · Triangular ordering
- [C610–614](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basis/Monomial.lean#L209) · [SF 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L116) · Monomial basis
- [C615–619](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basis/Elementary.lean#L187) · [SF 1.2-1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L150) · Elementary generators and transition counts
- [C620–622](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basis/Elementary.lean#L262) · [SF 1.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L322) · Infinite dual kernel
- [C623–624](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basis/FundamentalTheorem.lean#L116) · [SF 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L173) · Binary margin triangularity
- [C628–632](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basis/CompleteHomogeneous.lean#L76) · [SF 1.2-1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L150) · Complete functions and matrix counts
- [C633–634](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basis/CompleteHomogeneous.lean#L250) · [SF 3.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L747) · All-ones evaluations
- [C635–636](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Cauchy/Kernel.lean#L181) · [SF 1.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L322) · Infinite ordinary kernel
- [C647–649](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basis/PowerSum.lean#L96) · [SF 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L173) · Power sums and ordered blocks
- [C656–659](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Cauchy/PowerSum.lean#L50) · [SF 1.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L322) · Exponential kernels
- [C663](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L182) · [SF 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L465) · Specialization
- [C664–671](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/FiniteVariables/Restriction.lean#L40) · [SF 1.7](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L374) · Finite bases and involution
- [C672–681](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Specialization/Principal.lean#L273) · [SF 3.2-3.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L637) · Finite and stable evaluations
- [C682–687](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Specialization/Exponential.lean#L44) · [SF 3.4-3.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L704) · Exponential specializations
- [C692](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/ScalarProduct.lean#L245) · [SF 1.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L242) · Dual bases
- [C696–701](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L189) · [SF 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L348) · Skew coefficients and Kostka expansions
- [C707–709](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Schur/Kostka.lean#L141) · [SF 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L173) · Kostka triangularity
- [C721](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/CauchyIdentity.lean#L364) · [SF 1.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L322) · Schur Cauchy kernel
- [C723–727](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/CauchyIdentity.lean#L419) · [SF 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L173) · Integral change of basis and matrix counts
- [C738](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/SumSchurFun.lean#L584) · [SF 4.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L766) · Sum of Schur functions
- [C743–744](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/DualCauchyIdentity.lean#L224) · [SF 1.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L322) · Dual kernel
- [C755](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Schur/SkewAdjoint.lean#L35) · [SF 2.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L582) · Pieri products
- [C756–764](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Schur/SkewAdjoint.lean#L79) · [SF 2.1-2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L306) · Adjoints and skew coefficients
- [C765–767](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/JacobiTrudi.lean#L124) · [SF 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L393) · Skew determinants
- [C769–770](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/MurnaghanNakayama.lean#L471) · [SF 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L471) · Rim-hook multiplication
- [C789–795](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric.lean#L55) · [SF 5.1-5.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L1120) · Quasisymmetric bases and symmetric image
- [C796](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/SkewSchurFundamental.lean#L67), [C798](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/SkewSchurFundamental.lean#L104) · [SF 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L962) · Increasing partitions
- [C799–801](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/SkewSchurFundamental.lean#L143) · [SF 5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L988) · Descent expansion
- [C803–805](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric/PrincipalSpecialization.lean#L311) · [SF 5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L988) · Major specialization
- [C811–816](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/HookContent.lean#L481) · [SF 3.2-3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L489) · Hook-content specialization
- [C817](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/HookContent.lean#L935) · [SF 5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L988) · Major index formula
- [C819](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/MacMahonBox.lean#L393) · [SF 3.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L720) · Box product on the carrier of PlanePartitions 1.3
- [C847](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L198) · [SF 4.8](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L1086) · Cycle indicators
- [C849–850](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/PolyaEnumeration.lean#L279) · [SF 4.8](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L1086) · Pattern inventory
- [C852](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Schur/Kostka.lean#L156) · [SF 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L173) · Linear extension of dominance
- [C932–937](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L278) · [SF 4.3-4.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L669) · Plethystic rules
- [C939](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Plethysm/SchurPositivity.lean#L194) · [SF 6.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L1461) · Schur positivity
- [C940–941](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/WreathNormalizer.lean#L231) · [SF 6.1-6.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L1332) · Wreath embedding and characteristic
- [C955](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/WreathNormalizer.lean#L245) · [SF 6.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L1375) · Rationality of wreath character
- [C956](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Plethysm/NegPsumOne.lean#L77) · [SF 4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L669) · Negation and involution

#### EF · ExponentialFormulaAndLabelledStructures (10)

- [C009](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/CycleIndicator.lean#L657) · [EF 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialFormulaAndLabelledStructures/README.md#L343) · Permutation cycle indicator
- [C419](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/CompositionalFormula.lean#L350) · [EF 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/ExponentialFormulaAndLabelledStructures/README.md#L68) · Exponential formula
- [C420–421](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PowerSeries/EGFOperations.lean#L157) · [EF 1.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialFormulaAndLabelledStructures/README.md#L191) · Two derivative recurrences
- [C422–423](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/PermutationFormula.lean#L288) · [EF 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialFormulaAndLabelledStructures/README.md#L343) · Weights on cycles
- [C429–432](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PowerSeries/EGFOperations.lean#L66) · [EF 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialFormulaAndLabelledStructures/README.md#L163) · EGF operations

#### LP · FormalLaurentPuiseux (10)

- [C515–516](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L4240) · [LP 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/FormalLaurentPuiseux/README.md#L551) · Exponent embedding
- [C522–524](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/Puiseux/IsAlgClosed.lean#L109) · [LP 5.3-5.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/FormalLaurentPuiseux/README.md#L742) · Newton–Puiseux and algebraic closure
- [C525–527](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/Conjugates.lean#L211) · [LP 6.7](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/FormalLaurentPuiseux/README.md#L957) · Minimal denominator and conjugates
- [C528–529](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/Conjugates.lean#L335) · [LP 5.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/FormalLaurentPuiseux/README.md#L786) · Nonnegative roots

#### MO · MobiusFunctionsOfLattices (7)

- [C180–181](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/MoebiusAlgebra.lean#L344) · [MO 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/MobiusFunctionsOfLattices/README.md#L349) · Vanishing and its dual
- [C182](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/SemimodularMoebius.lean#L314) · [MO 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/MobiusFunctionsOfLattices/README.md#L201) · Rota sign theorem
- [C222–224](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/RLabeling.lean#L452) · [MO 6.1-6.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/MobiusFunctionsOfLattices/README.md#L420) · R-labelings and ideals
- [C303](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L42) · [MO 6.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/MobiusFunctionsOfLattices/README.md#L420) · R-labeling predicate

#### EU · EulerianPosetsAndCdIndex (16)

- [C172](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/MoebiusComputation.lean#L206) · [EU 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/EulerianPosetsAndCdIndex/README.md#L130) · Boolean Eulerian example
- [C210–213](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/ZetaPolynomial.lean#L626) · [EU 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/EulerianPosetsAndCdIndex/README.md#L78) · Incidence powers and zeta values
- [C247](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Eulerian/EulerianPoset.lean#L208) · [EU 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/EulerianPosetsAndCdIndex/README.md#L130) · Eulerian reciprocity
- [C248–249](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Eulerian/EulerianPoset.lean#L232) · [EU 2.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/EulerianPosetsAndCdIndex/README.md#L304) · Simplicial intervals
- [C250–252](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Eulerian/EulerianPoset.lean#L265) · [EU 2.3-2.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/EulerianPosetsAndCdIndex/README.md#L198) · Möbius functions of subposets
- [C253](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Eulerian/EulerianPoset.lean#L386) · [EU 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/EulerianPosetsAndCdIndex/README.md#L355) · Complement symmetry
- [C254](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Eulerian/EulerianPoset.lean#L653) · [EU 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/EulerianPosetsAndCdIndex/README.md#L221) · Toric symmetry
- [C255–256](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Eulerian/CDIndex.lean#L679) · [EU 3.1-3.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/EulerianPosetsAndCdIndex/README.md#L283) · cd-index and linear span
- [C257](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Eulerian/FlagHSpan.lean#L612) · [EU 3.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/EulerianPosetsAndCdIndex/README.md#L480) · Affine span

#### TA · TuttePolynomialAndArrangements (27)

- [C114–120](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L1475) · [TA 3.1-3.8](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TuttePolynomialAndArrangements/README.md#L295) · Affine and integral arrangement infrastructure
- [C183–184](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/HyperplaneArrangement/CharPoly.lean#L141) · [TA 3.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TuttePolynomialAndArrangements/README.md#L450) · Geometric intervals
- [C185–186](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/HyperplaneArrangement/CharPoly.lean#L377) · [TA 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TuttePolynomialAndArrangements/README.md#L346) · Central subfamilies and deletion–restriction
- [C187–189](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/HyperplaneArrangement/FiniteField.lean#L353) · [TA 3.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TuttePolynomialAndArrangements/README.md#L486) · Good reduction and point counts
- [C190–193](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/HyperplaneArrangement/Shi.lean#L141) · [TA 3.8](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TuttePolynomialAndArrangements/README.md#L540) · Shi arrangement
- [C194](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/HyperplaneArrangement/DeletionRestriction.lean#L479) · [TA 3.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TuttePolynomialAndArrangements/README.md#L427) · General position
- [C195–199](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/HyperplaneArrangement/Regions.lean#L624) · [TA 3.2-3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TuttePolynomialAndArrangements/README.md#L346) · Regions and relatively bounded regions
- [C200–202](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/HyperplaneArrangement/Regions.lean#L1178) · [TA 3.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TuttePolynomialAndArrangements/README.md#L427) · General position counts

#### DM · DirectedMatrixTreeAndBEST (21)

- [C470](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/Eulerian.lean#L386) · [DM 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L355) · Directed Euler criterion
- [C471](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/BEST.lean#L332) · [DM 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L400) · BEST with starting edge fixed
- [C472](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/BEST.lean#L382) · [DM 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L229) · Balanced arborescences
- [C473](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/MatrixTree.lean#L732) · [DM 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L163) · Directed cofactor
- [C474–476](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/LaplacianEigenvalues.lean#L90) · [DM 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L263) · Eigenvalue form and normalization
- [C477–478](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/LaplacianEigenvalues.lean#L272) · [DM 5.1-5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L437) · BEST via determinant and eigenvalues
- [C479](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/GraphMatrixTree.lean#L432) · [DM 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L229) · Parallel edges as symmetric multiplicities
- [C480](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/GraphMatrixTree.lean#L447) · [DM 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L263) · Multigraph eigenvalue product
- [C481–485](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/DeBruijnGraph.lean#L30) · [DM 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L441) · De Bruijn tours
- [C486](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/DeBruijnSequence.lean#L623) · [DM 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L478) · Zero-word normalization
- [C487](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/DeBruijnSequence.lean#L677) · [DM 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L441) · All marked starts
- [C496–497](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/DeBruijnGraph.lean#L117) · [DM 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L441) · Balanced connected de Bruijn digraph
- [C498](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/GraphMatrixTree.lean#L537) · [DM 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L355) · Complete graph conversion

#### SP · SpanningTreesAndShortestPaths (1)

- [C440](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/LabeledTree.lean#L109) · [SP 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SpanningTreesAndShortestPaths/README.md#L768) · Cayley on labelled vertices

#### BG · BienaymeGaltonWatsonTrees (2)

- [C447–448](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/PlaneForestWord.lean#L559) · [BG 2.1-2.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/BienaymeGaltonWatsonTrees/README.md#L310) · Ordered forests by type

#### LGV · NonintersectingPathsAndLGV (1)

- [C108](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/LatticePath/LindstromGesselViennot.lean#L245) · [SR 5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SieveMethodsAndRookTheory/README.md#L831) · Grid specialization of NonintersectingPathsAndLGV

#### QS · QSeriesPartitionsAndMockModularForms (3)

- [C047](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/Basic.lean#L265) · [QS 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/QSeriesPartitionsAndMockModularForms/README.md#L307) · Rectangle partitions and Gaussian coefficients
- [C053](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/DurfeeSquare.lean#L277) · [QS 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/QSeriesPartitionsAndMockModularForms/README.md#L210) · Euler expansion with a length marker
- [C055](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/QExponential.lean#L297) · [QS 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/QSeriesPartitionsAndMockModularForms/README.md#L210) · Distinct parts with a length marker

#### CA · ClassicalArithmeticCompletion (3)

- [C039](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/EulerNumber.lean#L608) · [CA 2.30](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/ClassicalArithmeticCompletion/README.md#L3124) · Secant and tangent series
- [C060](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Counting/FiniteDifference.lean#L178) · [CA 3.38](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/ClassicalArithmeticCompletion/README.md#L5896) · Gregory–Newton expansion on integer arguments
- [C062](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Counting/FiniteDifference.lean#L234) · [CA 3.43-3.57](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/ClassicalArithmeticCompletion/README.md#L6009) · Integer values via initial differences

#### DP · DifferentialPosets (11)

- [C283–284](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/Examples.lean#L171) · [DP 4.1-4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/a593cbb409d26bcbe602f9b566a1f74115684c91/TauCetiRoadmap/DifferentialPosets/README.md#L346) · Products and Young diagrams
- [C285–286](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/UpDownOperator.lean#L222) · [DP 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/a593cbb409d26bcbe602f9b566a1f74115684c91/TauCetiRoadmap/DifferentialPosets/README.md#L91) · Commutator and constant vector
- [C287–288](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/UpDownOperator.lean#L256) · [DP 2.2-2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/a593cbb409d26bcbe602f9b566a1f74115684c91/TauCetiRoadmap/DifferentialPosets/README.md#L159) · Saturated chain interpretation
- [C292](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/Spectrum.lean#L462) · [DP 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/a593cbb409d26bcbe602f9b566a1f74115684c91/TauCetiRoadmap/DifferentialPosets/README.md#L287) · Two-level characteristic polynomial
- [C294–295](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/HasseWalks.lean#L404) · [DP 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/a593cbb409d26bcbe602f9b566a1f74115684c91/TauCetiRoadmap/DifferentialPosets/README.md#L159) · Closed walks at the minimum
- [C296](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/HasseWalks.lean#L489) · [DP 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/a593cbb409d26bcbe602f9b566a1f74115684c91/TauCetiRoadmap/DifferentialPosets/README.md#L205) · Chain square sum
- [C306](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L74) · [DP 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/a593cbb409d26bcbe602f9b566a1f74115684c91/TauCetiRoadmap/DifferentialPosets/README.md#L91) · Differential predicate

#### TM · TransferMatrixMethod (9)

- [C402–403](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/AvoidingWords.lean#L348) · [TM 2.1-2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/f01ad0d9bdc155fa0078be2997b28bf978499044/TauCetiRoadmap/TransferMatrixMethod/README.md#L105) · Avoidance and cyclic traces
- [C406–408](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/VeryPureMonoid.lean#L423) · [TM 4.1-4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/f01ad0d9bdc155fa0078be2997b28bf978499044/TauCetiRoadmap/TransferMatrixMethod/README.md#L379) · Unique decoding and very purity
- [C409](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/VeryPureMonoid.lean#L543) · [TM 4.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/f01ad0d9bdc155fa0078be2997b28bf978499044/TauCetiRoadmap/TransferMatrixMethod/README.md#L485) · Very pure circular series
- [C410–411](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/VeryPureMonoid.lean#L560) · [TM 4.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/f01ad0d9bdc155fa0078be2997b28bf978499044/TauCetiRoadmap/TransferMatrixMethod/README.md#L485) · Derive logarithmic derivative and exponential forms
- [C412](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/VeryPureMonoid.lean#L600) · [TM 4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/f01ad0d9bdc155fa0078be2997b28bf978499044/TauCetiRoadmap/TransferMatrixMethod/README.md#L442) · Count distinct conjugates

#### SW · RepresentationTheory/SchurWeyl (70)

- [C603–604](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basic.lean#L233) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Grading and direct sum
- [C625–627](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basis/FundamentalTheorem.lean#L176) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Elementary basis and free generators
- [C637–646](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Omega.lean#L165) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Involution and complete generators
- [C650–652](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basis/PowerSum.lean#L225) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Rational power sum coordinates
- [C655](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/CycleTypeCard.lean#L177) · [SW 7.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L551) · Sign in cycle coordinates
- [C660–662](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Omega/PowerSum.lean#L290) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Involution and power sum expansions
- [C688–691](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/ScalarProduct.lean#L184) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Hall form
- [C693–695](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/ScalarProduct.lean#L263) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Norms and involution
- [C710–711](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Schur/Kostka.lean#L193) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Schur basis
- [C712–716](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/RowInsertion.lean#L953) · [SW 7.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L483) · Row insertion and biwords
- [C719–720](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/RSK.lean#L94) · [SW 7.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L483) · Permutation specialization
- [C722](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/CauchyIdentity.lean#L393) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Orthonormality
- [C735](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/RSK/Symmetry.lean#L174) · [SW 7.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L483) · Transpose
- [C745](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/OmegaSchur.lean#L269) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Schur conjugation
- [C746–754](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Bialternant/Alternant.lean#L134) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Finite alternants and bialternant comparison with ClassicalGroups 4.2
- [C774–775](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/Orthogonality.lean#L215) · [SW 7.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L551) · Character orthogonality
- [C778–784](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/CharacteristicMap.lean#L120) · [SW 7.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L730) · Characteristic and induction
- [C785–788](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/IrreducibleCharacter.lean#L222) · [SW 7.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L730) · Virtual characters and multiplicities
- [C837–838](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Schensted.lean#L577) · [SW 7.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L443) · Greene invariants and counts
- [C851](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/CycleTypeCard.lean#L145) · [SW 7.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L551) · Realizing cycle types
- [C853](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/FiniteVariables/SchurPolyBasis.lean#L88) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Scalar product
- [C859–860](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/ClassFunction.lean#L92) · [SW 7.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L730) · Virtual character closure
- [C900](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/LRTableauCount.lean#L233) · [SW 7.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L483) · Lattice word rule

#### CG · RepresentationTheory/ClassicalGroups (30)

- [C906–910](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/Character/WeightMultiset.lean#L416) · [CG 3.1-4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L313) · Weights and Laurent character
- [C911](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/Character/WeightMultiset.lean#L520) · [CG 4.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L936) · Eigenvalue evaluation
- [C912](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/Character/TorusWeightSpace.lean#L152) · [CG 4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L823) · Direct sums
- [C913–915](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/RationalCompleteReducibility.lean#L353) · [CG 3.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L421) · Reducibility and homogeneous pieces
- [C916–918](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/Character/HomogeneousComponent.lean#L238) · [CG 3.3-4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L357) · Classification and determinant twists
- [C919](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/Multiplicity.lean#L431) · [CG 4.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L912) · Multiplicities
- [C920–921](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/Dimension.lean#L53) · [CG 4.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L936) · Dimension at the identity
- [C922–926](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/SpecialLinear/RestrictSL.lean#L127) · [CG 3.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L375) · Restriction to the special linear group
- [C927–928](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/SpecialLinear/XiSchurBasis.lean#L327) · [CG 4.7](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L956) · Character basis
- [C929–930](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/TensorProductCharacter.lean#L150) · [CG 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L756) · Tensor products
- [C931](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/Composition.lean#L250) · [CG 4.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L873) · Composition
- [C938](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/CompositionPlethysm.lean#L226) · [CG 4.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L873) · Plethystic character
- [C953–954](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/RationalRepBasis.lean#L276) · [CG 0.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L158) · Basis criteria
- [C957](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Plethysm/SumSchurFun.lean#L276) · [CG 4.8](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L983) · Model representation

### Library results

#### Mathlib (12)

- [C008](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/CycleIndicator.lean#L597) · Mathlib [`card_of_cycleType`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Centralizer.lean#L695) · Restore the fixed points suppressed by cycleType
- [C052](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/Restricted.lean#L1014) · Mathlib [`card_odds_eq_card_distincts`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Enumerative/Partition/Glaisher.lean#L159) · Reverse the equality and identify the partition predicates
- [C056](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/Pentagonal.lean#L32) · Mathlib [`tprod_one_sub_X_pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Enumerative/Pentagonal/PowerSeries.lean#L145) · Expand pentagonalSeries by pentagonalSeries_eq_tsum
- [C073](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/GeneralLinearGroup.lean#L77) · Mathlib [`card_GL_field`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Card.lean#L122) · Factor the product into a power and a q-factorial
- [C167](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/MoebiusInversion.lean#L142) · Mathlib [`moebius_inversion_bot`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Enumerative/IncidenceAlgebra.lean#L576) · Forward implication only here. Use SymbolicMethodAndCombinatorialClasses 1.4 for the converse
- [C168](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/MoebiusInversion.lean#L172) · Mathlib [`moebius_inversion_top`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Enumerative/IncidenceAlgebra.lean#L540) · Forward implication here. Dualize the lower ideal converse
- [C169](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/MoebiusComputation.lean#L94) · Mathlib [`mu_prod_mu`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Enumerative/IncidenceAlgebra.lean#L650) · Evaluate the product at a pair of endpoints
- [C401](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/TransferMatrix.lean#L404) · Mathlib [`spectral_theorem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/Spectrum.lean#L143) · Specialize to real symmetric matrices
- [C587](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/Catalan.lean#L408) · Mathlib [`catalan_eq_centralBinom_div`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Enumerative/Catalan/Basic.lean#L102) · Rewrite the shifted binomial form
- [C653–654](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/CycleTypeCard.lean#L124) · Mathlib [`card_of_cycleType`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Centralizer.lean#L695) · Restore singletons in the partition and use orbit–stabilizer for centralizers
- [C848](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/PolyaEnumeration.lean#L337) · Mathlib [`sum_card_fixedBy_eq_card_orbits_mul_card_group`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Quotient.lean#L267) · Divide after casting into the rationals

#### TauCeti (15)

- [C015](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/Inversion.lean#L163) · TauCeti [`sum_pow_permCoxeterSystem_length`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/GroupTheory/Perm/Poincare.lean#L38) · Convert Coxeter length to inversions
- [C166](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/MoebiusInversion.lean#L111) · TauCeti [`mu_map`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Enumerative/IncidenceAlgebra.lean#L50) · Restrict to the interval and transport endpoints
- [C177](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/MoebiusAlgebra.lean#L220) · TauCeti [`sum_filter_sup_eq_top_mu_bot_eq_zero`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Enumerative/IncidenceAlgebra.lean#L99) · Apply the order dual for the meet form
- [C398](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/TransferMatrix.lean#L327) · TauCeti [`mk_trace_pow_succ_mul_charpolyRev`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/LinearAlgebra/Matrix/Charpoly/Zeta.lean#L79) · Multiply by X and identify traces with weighted closed walks
- [C554](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/DFinite.lean#L531) · TauCeti [`isDFinite_iff_pRecursive`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/RingTheory/PowerSeries/DFinite/Basic.lean#L605) · Align the last nonzero recurrence coefficient
- [C599](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/DFinite.lean#L638) · TauCeti [`isDFinite_zero`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/RingTheory/PowerSeries/DFinite/Basic.lean#L319) · Zero series
- [C605](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/YoungDiagramOf.lean#L104) · TauCeti [`ofPartition_conjugate`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Enumerative/Partition/Conjugate.lean#L169) · Transport conjugation to diagrams
- [C606](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/YoungDiagramOf.lean#L115) · TauCeti [`rowLen_ofPartition`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Young/Partitions.lean#L48) · Compare containment row by row
- [C607](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/Dominance.lean#L178) · TauCeti [`conjugate_dominates_conjugate_iff`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Enumerative/Partition/Conjugate.lean#L235) · Reverse dominance
- [C717–718](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/RSK.lean#L56) · TauCeti [`exists_robinsonSchenstedKnuth_eq_iff`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Young/KnuthCorrespondence.lean#L361) · Convert matrices to sorted pairs and transport both contents
- [C728](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/CauchyIdentity.lean#L525) · TauCeti [`sum_sq_standardCount`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/RepresentationTheory/Symmetric/Specht/SumOfSquares.lean#L61) · Transport indexing by diagrams
- [C818](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/HookContent.lean#L949) · TauCeti [`cast_standardCount_eq_factorial_div_prod_hookLength`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Young/HookLength/Formula.lean#L312) · Use the characteristic-zero quotient form at the rationals
- [C836](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Schensted.lean#L480) · TauCeti [`exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Young/LongestSubsequence.lean#L138) · Convert a permutation word to a tableau first row
- [C854](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/ClassFunction.lean#L219) · TauCeti [`standardCount_pos`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Young/StandardTableau/Reading.lean#L238) · Nonempty standard fillings

