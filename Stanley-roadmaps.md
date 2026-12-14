# Enumerative combinatorics in TauCeti

## Proposal for Chris Miller

I propose replacing the package in [draft #6060](https://github.com/TauCetiProject/TauCetiRoadmap/pull/6060)
with **fourteen new subject roadmaps, two companion roadmaps and amendments
to existing roadmaps**. File each amendment with the new work that uses it.
Keep the draft’s mathematical specifications wherever the same objects and conclusions
appear below. Its most useful design choice is to let existing roadmaps own the general
theorems. In particular, keep the symmetric-function, formal-series and representation
theory work in those families. Give each new roadmap a result that another project could
use without formalizing the rest of Stanley.

I would start with **word statistics and partition products**, together with
an extension of **StirlingLahAndBellNumbers** to finite distributions.
A function between two finite ordered sets gives three different questions. What survives
relabelling its source or target? How many inversions does its word have? What shapes
occur as its fibre sizes? These questions share elementary counting but lead to different
users, respectively occupancy models, labelled posets and Young’s lattice. They give a
small test of the proposed division before committing to the longer geometry and tableau
projects.

The mathematical sources are Richard P. Stanley’s *Enumerative Combinatorics*,
[Volume 1](https://doi.org/10.1017/CBO9781139058520) (EC1) and
[Volume 2](https://doi.org/10.1017/9781009262538) (EC2), **both in the second edition**.
The aim is the main results of the seven chapters and both appendices, with selected
further problems and applications. The [bibliography](COMB-bib.md) and [synopsis](SYNOPSIS.md) supply additional
sources and results. An S-number refers to a mathematical item in that synopsis. Where it
covers only a prerequisite, the entry names that prerequisite. Local proofs are candidates
for reuse after comparing the pinned libraries, with [coverage notes](COVERAGE.md) giving
the details. A C-number identifies an AxiomMath implementation reference. The
[statement register](#statement-register) gives the proposed owner and a separate link to
the corresponding specification or library result. A new mathematical target can have no
C-number.

## How to divide the draft

The numbers in this section refer to layers of the draft. The short names identify
the proposed roadmaps. Three of them designate sections to add to existing
roadmaps. **FD** extends StirlingLahAndBellNumbers on finite distributions,
**RQ** extends SymbolicMethodAndCombinatorialClasses on recurrences and
quasipolynomials, and **FR** extends FormalLagrangeInversion on forest degrees.
The [amendment plan](#amendments-to-file-with-the-new-subjects) specifies the
changes to these and related roadmaps.

- **[Counting](#counting)** Divide `PermutationStatistics` by object. Put compositions,
  submultisets, paths and distributions (§§0.2–0.3 and 6.1) in FD, §§1–4 and 5.1
  in WS and §§5.2–5.3 in YP. Give §0.1 to the symbolic method and §6.2 to RQ.
  Keep `MatricesOverFiniteFields` together as FF with an early output for flags.
  Retain `SieveMethodsAndRookTheory` as SR through rook equivalence. Give its unimodal
  sequences to YP and its grid, crossing lemma and determinant to the path roadmap.
- **[Order](#order-and-geometry)** From `GradedPosetsAndGeometricLattices` keep §§1–3 as GL.
  Combine §§4–5 with the zeta and binomial parts of `PPartitionsAndBinomialPosets`
  as IB. The rank and labelling parts form LPt. Put promotion with the tableau
  algorithms, beginning with a general construction on linear extensions.
- **[Series and geometry](#composition-trees-and-languages)** Split `QuasipolynomialsAndEhrhartTheory` after §2 into
  RQ and LE. Use `ExponentialStructuresAndPartitionLattice` §§1–2 and 4–5 for EX
  and §3 for FR. Put `NoncommutativeRationalAndAlgebraicSeries` §1 with forest
  codes in PT, §2 with walks in WX and §§3–5 in NS.
- **[Young diagrams](#young-diagrams-and-tableaux)** Divide `TableauCombinatorics` into algorithms (TAI, §§1–2
  and 4) and enumeration (TEN, §§3 and 5). Retain `PlanePartitions` as PP and
  use the bounded box product from SymmetricFunctions §3.5.
- **[Companions](#companion-roadmaps)** Offer DX alongside [DifferentialPosets, #3550](https://github.com/TauCetiProject/TauCetiRoadmap/pull/3550)
  and WX alongside [TransferMatrixMethod, #3904](https://github.com/TauCetiProject/TauCetiRoadmap/pull/3904).
  Agree on the shared definitions with those authors before filing. Their proposals
  are independent of acceptance of this family.

## Counting

### FD · Amendment to StirlingLahAndBellNumbers

Start with functions from an $n$-set to an $m$-set. Identify the orbits for relabelling
either set or both, separately for all maps, injections and surjections. Give explicit
bijections with occupancy vectors, set partitions and integer partitions. Use the existing
Stirling results for numerical evaluation. Unit-step paths are words of prescribed
content, giving the multinomial fibre count. Identify weak compositions with
occupancy vectors and bounded ones with submultisets of given size. For positive
parts compare the separator bijection in S 10.10 with Aigner, Exercise 3.64,
p. 132 and EC1, §1.2, p. 18.

Refine the twelvefold way by the numbers $a_j$ of nonempty fibres of size $j$.
For $\sum j a_j=n$ and $k=\sum a_j\le m$, the count with both sets labelled is

$$
m^{\underline{k}}\frac{n!}{\prod_{j\ge1}(j!)^{a_j}a_j!}.
$$

First form the blocks, then inject them into the boxes. This also proves the empty
case, with one map when $n=m=0$. Summing at fixed $k$ gives the occupancy count
$m^{\underline{k}}S(n,k)$ and supplies a test for EX’s partial Bell polynomials.

EC1, Proposition 1.2.1, p. 22 and the twelvefold way, p. 73.
Aigner, *A Course in Enumeration*, p. 34, organizes the distributions.
Charalambides, *Enumerative Combinatorics* (2002), pp. 340–343, supplies the
occupancy interpretation. See S 8.3 for weighted blocks. Axiom [`ncard_latticePaths`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/LatticePath/UnitStep.lean#L84) and [`card_quot_ballsEquiv`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Counting/TwelvefoldWay.lean#L142).

### WS · WordAndPermutationStatistics

Give the inversion table bijection, record and cycle correspondences, descent
containment counts and the distribution of inversions on words with fixed content.
Export the latter as a polynomial q-multinomial, usable at $q=1$ without division.
Prove Foata’s equidistribution of inversions and major index, then the joint
statistic identities, increasing-tree correspondences, avoidance examples and the
permutation cd-index. Define descents by adjacent positions and specify the shift
from zero-based indices before summing them for the major index.

Compare the descent polynomial coefficientwise with S 7.9 and derive Worpitzky’s
identity with the same indexing. [COMB’s Eulerian results](COMB/Stirling/Eulerian.lean)
include `card_descents_eq_eulerian`. Test alternating permutations against S 14.6.
Require Foata’s map to preserve the inverse descent set.
EC1, Proposition 1.4.6, p. 35, Theorem 1.4.8, p. 38 and Proposition 1.7.1, p. 56.
Aigner, pp. 27–29 and 40, treats inversions and multiset words.
Graham, Knuth and Patashnik, *Concrete Mathematics*, pp. 267–269, count ascents.
Complementing the values converts that statistic to descents. Axiom [`sum_X_pow_maj`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/MajorIndex.lean#L640) and [`sum_wordsOf_X_pow_numInversions`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/QBinomial.lean#L530).

### YP · PartitionProductsAndShapes

Identify partitions by row lengths, column counts and multiplicities. Prove
conjugation, bounded multiplicity products, rectangle enumeration, the two-variable
Durfee identity and the unimodal sequence and V-partition applications. Use the
Gaussian polynomial of S 10.5 and compare the diagonal hooks with the
[self-conjugacy bijection](COMB/Partitions/SelfConjugate.lean) of S 10.9.

Include two second-edition targets from **EC2, supplementary problems 1–2, p. 575,
solutions p. 626**. For a partition of $n$, an addable box chooses either a new row
or a distinct positive row length $d$. Delete one row of length $d$, taking $d=0$
for a new row. The inverse restores that row and adds the box in the first eligible
row. Thus the number of cover pairs starting at rank $n$ in Young’s lattice is
$\sum_{j=0}^n p(j)$. Compare with the coefficient of $x$ in DX 4 for $r=1$.
For Durfee side exactly $s$, cutting off the square leaves two partitions with
parts bounded by $s$ after conjugating one piece. The series is
$q^{s^2}/\prod_{i=1}^s(1-q^i)^2$. Both checks include the empty diagram.

EC1, Proposition 1.8.6, p. 65 and §2.5, p. 211. Aigner, pp. 38 and 126, treats
rectangles. Pak, *Partition bijections, a survey*, pp. 13 and 22, gives the
Durfee and odd versus distinct perspectives. Axiom [`tsum_monomial_count_mem_eq_tprod`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/Restricted.lean#L225), [`inv_tprod_one_sub_eq_tsum_durfee`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/DurfeeSquare.lean#L723) and [`powerSeries_numVPartitions_eq`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/UnimodalSequence.lean#L299)
supply related identities. The cover-pair bijection is a separate target.

### FF · FiniteFieldEnumeration

First count subspaces and flags of prescribed dimensions over a field of $q$
elements. Count bases adapted to a flag and compare with WS’s q-multinomial
evaluated at $q$. Supply the trace-zero application through triangular cells.
Next classify endomorphisms by partitions indexed by monic irreducibles, prove
the primary centralizer formula and assemble the cycle index. Excluding the factor
$X$ gives invertible matrices. Test the specialization to scalar matrices against
the full general linear group and the nilpotent restriction against the single
primary factor $X$.

EC1, Propositions 1.7.2–3, pp. 57–59 and §1.10, pp. 81–89.
Aigner, Exercises 1.74 and 5.37, pp. 43 and 201, gives the subspace count
and the Möbius number of the same lattice. Compare S 10.5 and Ardila in
Bóna’s *Handbook of Enumerative Combinatorics* (2015), p. 73. The centralizer
calculation requires the additional module structure in Stanley. Axiom [`card_finrank_eq_qBinom_eval`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/SubspaceCount.lean#L115),
[`card_completeFlag`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/BruhatDecomposition.lean#L477) and [`centralizerCount_eq_prod`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/CentralizerCount.lean#L53).

### SR · SieveAndRookTheory

Give the weighted sieve, cancellation by involutions and the involution principle.
For a board in an $n$ by $n$ square prove
$\sum_j h_j t^j=\sum_k r_k(n-k)!(t-1)^k$ by marking a subset of the hits.
Here $h_j$ counts permutations with exactly $j$ hits and $r_k$ counts placements
of $k$ nonattacking rooks. Follow with circular exclusions, the ménage problem,
Ferrers factorization and rook equivalence. The empty board gives $n!$ at zero
hits. Export the factorization in the falling factorial basis for normal ordering.

EC1, Theorem 2.4.1, p. 207. Riordan, *An Introduction to Combinatorial Analysis*,
pp. 163–168 and 180, treats the exclusions, boards and hits. Mansour and Schork,
*Commutation Relations, Normal Ordering, and Stirling Numbers*, p. 39, give the
rook interpretation. Start with S 4.3 and
[finite subset inversion](COMB/GeneratingFunctions/Inversion.lean). Axiom [`hitPolynomial_eq_sum_rookNumber`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/RookPolynomial.lean#L313) and [`sum_rookNumber_mul_descPochhammer_ferrersBoard`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/FerrersBoard.lean#L231).

## Order and geometry

### GL · GradedAndGeometricLattices

Develop ranks from covers, products, ideals, subspaces and flats. Use Mathlib’s
order, grading, lower set and finite partition types. Prove the representation of
a finite distributive lattice by ideals of its join-irreducibles. For the locally
finite extension state the finiteness conditions on principal ideals explicitly.
Prove the modularity criteria, relative complement results and geometric lattice
theorem for flats of a vector configuration. Export the order isomorphism between
partitions and flats of the complete graphic matroid as a test of rank
$n-\#\text{blocks}$, with finer partitions below coarser ones.

EC1, §§3.4–3.5, pp. 252–256 and §3.10, p. 277.
Kung, Rota and Yan, *Combinatorics: The Rota Way*, pp. 168–169, treat the
geometric partition lattice. Ardila, *Handbook*, p. 127, gives the flats
interpretation. This supplies examples for S 4.4. Axiom [`isGeometricLattice_flats`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Lattice/Flats.lean#L244) and [`lowerSet_distrib_coe_sup_coe_inf_coe_bot`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Lattice/Distributive.lean#L57).

### IB · IncidenceAlgebrasAndBinomialPosets

Start from interval transport and units in the incidence algebra. Interpret powers
of zeta by multichains and prove the zeta polynomial formula with endpoint
conventions stated separately for bounded intervals and general finite posets.
Include alternating chain counts, the order complex, Möbius algebra and crosscuts.
In a binomial poset let $B(n)$ count maximal chains in each length-$n$ interval.
Counting chains through rank $k$ gives $B(n)/(B(k)B(n-k))$ elements there.
Over $\mathbb Q$ send a function of interval length to $\sum f(n)x^n/B(n)$.
Prove convolution becomes multiplication. Test Boolean and subspace intervals,
then treat periodic selections of ranks and their descent enumerators.

EC1, Proposition 3.7.1, p. 264, §3.9, p. 275, §3.12, p. 291 and §3.18, p. 324.
Kung, Rota and Yan, pp. 106–107 and 121, give the triangular matrix and zeta
power interpretations. Aigner, Theorem 5.5, p. 194, complements S 4.4.
Use [COMB’s inversion theorems](COMB/GeneratingFunctions/Mobius.lean) for the
converse on finite lower ideals. Axiom [`zeta_pow_apply`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/Basic.lean#L343), [`eval_zetaPolynomial`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/ZetaPolynomial.lean#L332) and [`IsBinomialPoset.coe_reducedIncidenceAlgebra`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/BinomialPoset.lean#L849).

### LPt · LabelledPosetsAndRankSelection

Define the flag counts of a finite graded poset and their subset transform.
Express rank selection in Boolean and subspace lattices by descent sets, with
FF supplying the subspace flags. For a finite poset with distinct labels,
partition its compatible maps into disjoint cones indexed by linear extensions.
Export the multivariate series indexed by elements, its principal specialization
and the bounded order polynomial. Prove complementary-labelling reciprocity
$\Omega_\omega(-m)=(-1)^{|P|}\Omega_{\bar\omega}(m)$ with the same target
chain of size $m$ on the right. Check weak against strict maps on a chain.
Leave the fundamental quasisymmetric expansion to SymmetricFunctions and the
natural-label polytope interpretation to OrderAndChainPolytopes.

EC1, Theorem 3.13.1, p. 294 and §3.15, pp. 301–305. Ardila, *Handbook*,
pp. 77–79 and 107, links order polynomials to polytopes. Adin and Roichman,
*Handbook*, pp. 903–904, give the tableau example of linear extensions.
S 4.3 and 7.9 provide the subset transform and the antichain specialization.
Axiom [`flagH_submodule_eq_sum`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/RankSelection.lean#L728), [`compatGF_mul_compatDen`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/GeneratingFunction.lean#L303) and [`isPOmegaPartition_iff`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L49).

### RQ · Amendment to SymbolicMethodAndCombinatorialClasses

Start with coefficient comparison and S 4.2. Separate a finite exceptional prefix
from the proper fraction. Characterize the minimal eventual recurrence by the
reduced denominator normalized at zero. Compare expansions at zero and infinity.
Over $\mathbb C$ characterize quasipolynomials of period dividing $m$ and degree
at most $d$ by **proper** fractions with denominator dividing
$(1-x^m)^{d+1}$. Record the least period from actual poles after cancellation,
using period one for the zero sequence. Include the polynomial criterion by
iterated differences on all integers, useful when evaluating at negative inputs.

EC1, Theorem 4.1.1, pp. 464–465 and Proposition 4.4.1, p. 474.
Kauers and Paule, *The Concrete Tetrahedron*, Theorems 3.1 and 4.3, pp. 47 and 74,
separate polynomial sequences from recurrence theory over arbitrary fields.
[COMB’s rational series](COMB/GeneratingFunctions/Rational.lean) provide
`exists_mk_eq_mul_inv_iff` under a nonzero constant term. Axiom [`exists_polynomial_iff_fwdDiff_iter_eq_zero`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Counting/FiniteDifference.lean#L167),
[`tfae_isCoprime_not_exists_shorter_recurrence_degree_eq`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/MinimalRecurrence.lean#L293) and [`isQuasipolynomialDegLE_iff_exists_mk_mul_one_sub_X_pow_pow`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/Quasipolynomial.lean#L239).

### LE · LatticePointEnumeration

Give the rational cone of nonnegative solutions, slack-variable equivalences,
triangulation and face intervals. Enumerate lattice points in simplicial cones by
half-open parallelepipeds. Prove reciprocity before specialization and require a
positive grading for finite coefficients. Homogenize a nonempty bounded rational
polytope $P$ of relative dimension $d$. Prove quasipolynomiality with period
dividing a denominator and $L_P(-m)=(-1)^d L_{\mathrm{relint}\,P}(m)$ for $m>0$.
For a lattice polytope compute the leading coefficient in the affine lattice,
giving its fundamental domain volume one. A point has count one even at zero.
Apply the method to ordinary and symmetric magic squares, exposing the line-sum
monoid independently of the Ehrhart calculation.

EC1, §4.5, p. 484 and §4.6, pp. 488–496. Ardila, *Handbook*, pp. 102–105,
discusses Ehrhart theory including lower dimension. Use S 4.2 through RQ.
Axiom [`paraSet_finite_and_paraSetBar_finite`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/SimplicialMonoid.lean#L78), [`exists_polynomial_natDegree_eval_eq_magicCount`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/BirkhoffPolytope.lean#L1002) and [`exists_natDegree_lt_ehrhartSeries_mul_ehrhartDenominator`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/EhrhartQuasipolynomial.lean#L62).

## Composition, trees and languages

### EX · PartitionIncidenceAndExponentialStructures

Identify lower partition intervals with products over blocks and upper intervals
with partitions of the block set. For multiplicative functions in characteristic
zero over a field, with convolution in lower-then-upper order, prove
$E_{f*g}=E_g(E_f)$ for the exponential series of their interval values starting
at size one. This **reverses** the factors. For a direct check, the coefficient
at size $n$ in exponential normalization is
$\sum_k g(k)B_{n,k}(f(1),f(2),\ldots)$. Compare the
[partial Bell polynomial sum](COMB/Bell/Polynomial.lean) of S 8.3 with the
[exponential Riordan product](COMB/RiordanArray/Exponential.lean) of S 12.5.
For the group law require invertible linear coefficients. The convolution
formula itself also accepts a zero linear coefficient.

Develop types and the denominator sequence for exponential structures, then the
matched-partition examples and matrices with fixed line sums. Here a decomposition
into components is the output. LE counts all matrices as the line sum varies.
EC2, Theorem 5.1.11, p. 8, Definition 5.5.1, p. 45, Example 5.5.2(d),
p. 47, Theorem 5.5.4, p. 48 and Proposition 5.5.8, p. 52. Comtet,
*Advanced Combinatorics*, pp. 133–134, gives the Bell coefficients. Bergeron,
Labelle and Leroux, *Combinatorial Species and Tree-like Structures*, pp. 40–46
and 96, give substitution and weights. Axiom [`exists_orderIso_Icc_inducedBlockPartition`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/PartitionLatticeInterval.lean#L297), [`multiplicativeEGF_mul`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/MultiplicativeFunction.lean#L498), [`isExponentialStructure_iff`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L90) and [`sqFactorialSeries_numByIrreducibleType_eq_exp`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/LineSumIrreducible.lean#L365).

### FR · Amendment to FormalLagrangeInversion

Model a rooted forest by a parent function terminating at a root. Adjoining one
vertex above all roots identifies it with a planted tree with specified neighbours.
Use the directed matrix-tree minor to count forests on $V$ with prescribed
nonempty root set $R$. Write $n=|V|$, $k=|R|$ and mark a child by its parent’s
variable. For $k<n$ prove the stronger fixed-root polynomial

$$
\sum_F \prod_{v\in V}x_v^{\#\mathrm{children}_F(v)}
=\left(\sum_{v\in R}x_v\right)\left(\sum_{v\in V}x_v\right)^{n-k-1}.
$$

For $k=n$ the polynomial is one. Summing over root sets recovers
$\binom{n-1}{k-1}(\sum x_v)^{n-k}$, so comparison of coefficients gives both
ordered degrees and types. At all weights one compare with S 15.6. Weight each
root by $u$ and sum over $k$ to get $u(u+n)^{n-1}$ for $n>0$. Splitting two
root colours by components gives the binomial identity of S 11.9, with constant
term one at size zero. Compare [COMB’s Abel polynomial](COMB/UmbralCalculus/Abel.lean)
at parameter $-1$.

EC2, Propositions 5.3.1–2, pp. 24–26 and Theorem 5.3.4, p. 30.
Compare the parent map with the unique paths to the roots in
[COMB’s graph model](COMB/Catalan/RootedForest.lean) and the
[fixed-root count](COMB/Catalan/LabelledTree.lean) in `mul_natCard_isRootedForest_roots`.
Use `natCard_isRootedForest` for the sum over all root sets of given size.
Pitman, *Combinatorial Stochastic Processes*, p. 208, gives the forest volume
formula. Drmota, *Handbook*, pp. 311–312, treats degree sequences. Comtet, pp. 128–130,
supplies the Abel identity. Axiom [`PlantedForest.ext`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L3365), [`card_numChildren_eq`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/DegreeSequence.lean#L140) and [`sum_prod_X_pow_numChildren`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/DegreeSequence.lean#L75).

### PT · PlaneTreesAndDissections

For allowed outdegrees, construct plane trees and prove finiteness at each size.
The vertex series satisfies $T=x\sum_{j\in S}T^j$ for allowed set $S$.
Specialize [COMB’s weighted plane trees](COMB/Catalan/PlaneTree.lean) at the
indicator of $S$. Apply formal Lagrange inversion for the type counts and compare with depth-first
codes. Carry binary trees through bracketings to triangulations, then general
trees to dissections, stating separately whether leaves or internal nodes carry
the size. Test $n$ internal binary nodes against an $(n+2)$-gon. Use the existing
Fuss–Catalan theorem for fixed arity.

EC2, Theorem 5.3.10, p. 36 and Proposition 6.2.1, p. 184. Flajolet and
Sedgewick, *Analytic Combinatorics*, pp. 74–76, give tree codes.
Graham, Knuth and Patashnik, pp. 360–363, give the rotation count of S 3.5.
Compare S 15.2–5 and the [COMB cycle lemma](COMB/LagrangeInversion/CycleLemma.lean)
by reversing the word and negating the increments to exchange suffix and prefix
conditions. Axiom [`exists_bijOn_sTrees_stepSeqs`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/PlaneSTree.lean#L203) and [`ncard_polygonTriangulations`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/Dissection/Bijection.lean#L411). Include the following two milestones here.

#### FC · Circular decoding of plane forests

**Shared definitions.** Use BG 2.1 and 2.4 for depth-first codes and the cycle lemma.
Use TM 4.2 for unique circular factorization. The letters here are natural numbers.
Keep the purely combinatorial definition independent of finiteness of the alphabet.
That hypothesis belongs to unrestricted sums over all words of a given length.

1. **Cuts, C445.** For a word $w$ of outdegrees put $h(w)=\sum_{a\in w}(a-1)$
   in the integers. A tree word has height $-1$ and nonnegative proper prefix heights.
   Let $B$ be the set of tree words. Identify the words in $B^*$ with the forest
   codes, including the empty forest. Cutting at successive first visits to
   $-1,-2,\ldots$ gives unique decoding. Prove that any cyclic cut producing
   another forest code is a tree boundary. Equivalently, if $uv,vu\in B^*$,
   then $u,v\in B^*$. EC2, Lemma 5.3.6, p. 32.
   [Axiom’s very purity proof](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/PlaneForestWord.lean#L421).

2. **Rotations, C446.** A **nonempty** word has a rotation in $B^*$ exactly when
   $h(w)<0$. The forward implication uses additivity and the reverse uses BG’s
   count of valid rotation indices. EC2, Lemma 5.3.7, p. 33 requires this qualification
   because the empty word belongs to $B^*$ and has height zero.
   For $[1,0,1,0]$, two valid rotation indices produce one distinct forest word.
   Keep the two counts separate.
   [Axiom’s qualified statement](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/CycleLemma.lean#L209).

### NS · NoncommutativeSeries

Define series on words by finite convolution over cuts. Prove the unit criterion,
rational closure and equivalence with finite linear representations over a finite
alphabet. Treat proper polynomial systems with zero constant solution, characteristic
series of unambiguous languages and the identity language of a free group.
Prove abelianization under a finite-fibre or summability condition, then algebraicity
of sums at prescribed free reduction and constant terms of Laurent polynomial powers.

EC2, Definition 6.5.1, p. 211, Theorem 6.5.7, p. 217, Definition 6.6.1, p. 219
and Theorem 6.7.1, p. 226. Flajolet and Sedgewick, pp. 49–52, supply the
regular-language test case. Use deterministic automata to avoid counting several
accepting runs for one word. Compare the commutative diagonal with S 2.5 and
Melczer, *An Invitation to Analytic Combinatorics*, Proposition 3.7, p. 103.
Axiom [`NCPowerSeries.isRational_iff_isRecognizable`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/Schutzenberger.lean#L203) and [`isAlgebraic_hsum_wordsOver`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/Diagonal.lean#L244). Keep the [direct diagonal theorem](COMB/DFinite/Rational.lean)
over any field available independently.

## Young diagrams and tableaux

### TAI · TableauAlgorithms

Start with adjacent swaps of incomparable elements in a linear extension. Define
promotion and evacuation and prove their operator identities before specializing
to standard tableaux. Identify skew tableaux with chains of diagrams. Build
standardization, reading words, Knuth equivalence, row and column insertion and
Greene invariants on the existing insertion interface. Prove slide independence,
growth rules and the reflection description of evacuation. Give ordinary and dual
matrix correspondences, with transposition swapping the two ordinary tableaux.
Include the inversion-poset description of the first row as the list of least
possible final values for increasing subsequences of each length. Its length
alone loses information needed to update the row.

EC1, Theorem 3.20.1, p. 331. EC2, Theorems 7.11.5, 7.13.5 and 7.14.2,
pp. 353, 363 and 367, and Appendix 1, pp. 688, 693 and 700.
Aigner, pp. 367–373, especially Theorem 8.15, p. 370, supplies the matrix
form. Adin and Roichman, *Handbook*, pp. 903–904 and 908–912, connect extensions,
slides and insertion. S 15.2 supplies the two-row check used below.
Axiom [`evacuation_evacuation_labelFn`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Promotion/PromotionEvacuation.lean#L448), [`rsk_firstRow_eq_rTerm`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Schensted.lean#L465) and [`insertWord_filter_lt`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Knuth/KnuthEquivalence.lean#L139).

### TEN · TableauEnumeration

Transport descents of a permutation to its recording tableau and inverse
descents to its insertion tableau. Count paired descent sets by summing products
over common shapes. Derive the double Eulerian identities with WS’s convention.
Treat reverse Kostka numbers, border strips and skew characters. Use rectification
to count Littlewood–Richardson coefficients, prove independence of the chosen
standard target and compare with intertwining numbers and Berenstein–Zelevinsky
patterns. Export the counts to the representation roadmaps.

As a joint target with the symbolic method, prove the following for every $n\ge1$ and $1\le k\le n$. A standard tableau of shape
$(n,n)$ gives a Dyck word by recording the row of each successive entry.
Descents are exactly peaks. Thus the number with $k$ descents is
$\binom nk\binom n{k-1}/n$ by S 15.3 and
[`card_filter_numPeaks_eq_narayana`](COMB/Catalan/Ballot.lean).
Summing over $k$ must agree with the hook-length count.

EC2, Lemma 7.23.1, p. 418, Corollary 7.23.9, p. 422 and **Theorems
A1.5.1 and A1.6.4, pp. 704 and 712**. These last two locators matter when
using the Axiom appendix files. Aigner, p. 361, treats Kostka numbers.
Adin and Roichman, *Handbook*, pp. 951 and 954, treat descents and slides.
Propp, *Handbook*, p. 564, describes the related tiling interpretation of
Littlewood–Richardson coefficients. Axiom [`sytDescentSet_recording_eq_descentSet`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric/RSKDescent.lean#L363), [`sum_X_pow_imaj_mul_X_pow_maj`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/DoubleEulerian.lean#L386), [`lrCoeff_eq_card_jdtEquiv`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/JeuDeTaquinRule.lean#L216) and [`lrCoeff_eq_card_isBZPattern`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/BZPattern.lean#L1413).

### PP · PlanePartitions

Define a plane partition as a finitely supported antitone array on pairs of
naturals. Give the equivalent solid diagram and the action permuting the three
axes. Prove the trace and size products, including symmetric arrays, using the
merge bijection and RSK. Transport the SymmetricFunctions box theorem to these arrays

$$
\sum_{\pi\subseteq a\times b\times c}q^{|\pi|}
=\prod_{i=1}^a\prod_{j=1}^b
\frac{1-q^{i+j+c-1}}{1-q^{i+j-1}}.
$$

Include zero side lengths. Use q-integers before evaluation at one, then transport the
count to lozenge tilings of a hexagon with cyclic side lengths $a,b,c,a,b,c$
for positive sides. For fixed-shape reverse plane partitions require the actual
hook-path bijection and weight theorem.

EC2, Theorems 7.20.1, 7.21.2, 7.21.7 and 7.22.1, pp. 402, 410, 413 and
416–417. Aigner, p. 377, treats plane partitions. Propp, *Handbook*, p. 545,
gives the tiling correspondence. S 10.1 and 10.5 supply the one-row product
tests. Axiom [`hasSum_trace_size_planePartitionsRC`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/GeneratingFunction.lean#L286), [`sum_size_subset_box`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/MacMahonBox.lean#L393) and [`weakRPPGenFun_mul_prod_one_sub_X_pow_hookLength`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/ReversePlanePartition.lean#L336).

## Companion roadmaps

### DX · DifferentialPosetSeries

Start with EC1, Definition 3.21.1, p. 334. Mansour and Schork, pp. 195–196,
give the normal-ordering model for the operator identities. S 1.3 and 1.6
cover scalar formal differentiation and exponentials. Here only the formal
variable and scalar factors commute with every coefficient. Use YP’s cover
count as an independent test of the rank sum.

**Shared definitions.** Use DP 1.2, 2.1–2.4 and 3.2. DP supplies the commutator on
integer-valued functions, finiteness of ranks, walks from the bottom to a fixed vertex,
chain counts and the characteristic polynomial on two levels. The extra work is formal
operator calculus and summation over starting or ending ranks. The three operator identities
make sense without a poset.

1. **Formal exponentials, C289–291.** Let $A$ be a unital associative $\mathbb Q$-algebra,
   $D,U\in A$ and $DU-UD=r1_A$ with $r\in\mathbb Q$. In $A[[x]]$ with central variable $x$,
   set $E_a(x)=\sum_{n\ge0}a^nx^n/n!$. Give its coefficient, derivative and product laws
   for commuting elements. Prove, for $g\in\mathbb Q[t]$,

   $$
   E_{U+D}=e^{rx^2/2}E_U E_D,\qquad
   E_D g(U)=g(U+rx)E_D,\qquad E_D E_U=e^{rx^2}E_U E_D.
   $$

   Extend the middle identity coefficientwise in a second formal variable.
   The relation $DU^m=U^mD+mrU^{m-1}$ for $m\ge1$ fixes the sign.
   EC1, Theorem 3.21.6, pp. 337–338.
   [Axiom’s operator proof](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/UpDownOperator.lean#L538)
   works in a general algebra.

2. **The all-ones vector, C297–299.** Let $P$ be an $r$-differential poset with
   $r\ge1$, a least element, finite principal ideals and grading starting at zero.
   On functions $P\to\mathbb Q$, $U$ sums over lower covers and $D$ over upper covers.
   Prove that both sums are finite and transport DP’s commutator by the same finite
   coefficient calculation. The constant function $\mathbf1$ belongs to this product
   space even when $P$ is infinite. Define the action of each coefficient and prove

   $$
   E_D\mathbf1=e^{rx+rx^2/2}E_U\mathbf1,\quad
   E_{U+D}\mathbf1=e^{rx+rx^2}E_{2U}\mathbf1,\quad
   E_D E_U\mathbf1=e^{rx+3rx^2/2}E_{2U}\mathbf1.
   $$

   The first-order check is $D\mathbf1=U\mathbf1+r\mathbf1$.
   EC1, Theorem 3.21.9, p. 340.

3. **Bottom counts, C300–301.** Let $a_{n,k}$ count saturated upward chains of $k$ steps
   starting anywhere at rank $n$, and $b_k$ all $k$-step Hasse walks starting at the
   minimum. Evaluate the first two identities at the minimum. The EGFs of $a_{0,k}$
   and $b_k$ are $e^{rx+rx^2/2}$ and $e^{rx+rx^2}$ respectively. Relate the first to
   the finite sum in DP 2.4. At length two the counts are $r^2+r$ and $r^2+2r$.
   EC1, Theorem 3.21.10, p. 340.

4. **Rank sums and traces, C302 and C293.** Write $p_n=|P_n|$, $p_{-1}=0$ and
   $F(q)=\sum_{n\ge0}p_nq^n$. In $\mathbb Q[[q]][[x]]$ prove

   $$
   \sum_{n,k\ge0}a_{n,k}q^n\frac{x^k}{k!}
   =F(q)\exp\left(\frac{rx}{1-q}+\frac{rx^2}{2(1-q^2)}\right).
   $$

   At $x=0$ recover $F$, and at $q=0$ recover the first EGF of DX 3.
   Independently use DP 3.2 to count closed walks of length $2m$ in the subgraph
   on ranks $j-1,j$ starting on the upper level, summed over starting vertices.
   For $j,m\ge1$ the count is $\sum_{s=1}^j(p_{j-s}-p_{j-s-1})(rs)^m$.
   The two diagonal blocks of the even power have equal trace by cyclicity. The full
   trace counts both starting levels. For $m=0$ use $p_j$ directly.
   EC1, Theorem 3.21.11, p. 342 and Corollary 3.21.13, p. 345.
   [Axiom’s rank calculation](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/HasseWalks.lean#L810)
   is the principal implementation reference.

### WX · WeightedWalkEnumeration

Ardila, *Handbook*, pp. 44–45, gives the matrix method and Propp, p. 548,
a tiling application. Use S 4.2 for rationality and S 10.10 for the
unweighted composition check. In WX 4 take each weight function equal to $1/k$
over the rationals. For $k\ge2$ the result counts compositions with at least
$k-1$ parts and has series $(x/(1-x))^{k-1}/(1-x/(1-x))$. A small independent target is the transfer
matrix for domino tilings of a two-row strip. A column with no incoming
domino admits a vertical domino or two outgoing horizontals. Two incoming
horizontals force no outgoing ones. From the empty boundary these are the
only reachable states. Recover $1/(1-x-x^2)$ including the empty strip.

**Shared definitions.** TM covers forbidden factors, cyclic words, clusters and free
submonoids. It recalls the matrix resolvent. The proposed addition supplies the walk
interpretation for arbitrary finite arrow families, its degree bound and two applications.
Use the finite-arrow convention of DM and the existing
[ArrowWalk](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Network/Walk.lean)
over a quiver. Keep parallel arrows distinguishable.

1. **Walks and cofactors, C395–397.** With finite vertices and arrows and weights in a
   commutative semiring, let $A_{ij}$ sum the weights of arrows from $i$ to $j$.
   The weight of a walk is the product along it. Prove $(A^n)_{ij}$ is the sum over
   walks of length $n$ from $i$ to $j$, including the empty walk at $i=j$.
   Over a commutative ring put $Q=\det(I-xA)$ and $W_{ij}=\sum_n(A^n)_{ij}x^n$.
   Prove $QW_{ij}=\mathrm{adj}(I-xA)_{ij}$ using
   [Matrix.coeff_adjugate_one_sub_X_smul_apply](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/LinearAlgebra/Matrix/Charpoly/Reverse.lean#L127).
   Over a nontrivial ring on $d$ vertices bound the numerator degree by $d-1$
   when $i,j$ exist, and prove $\deg Q=d-\mathrm{mult}_0(\chi_A)$.
   Use degree before cancellation. EC1, Theorems 4.7.1–4.7.2, pp. 500–501.

2. **Trace and spectrum, C398–401.** Sum over matching endpoints. For the series
   $C$ of **positive-length** closed walks prove $QC=-xQ'$ by multiplying
   [Matrix.mk_trace_pow_succ_mul_charpolyRev](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/LinearAlgebra/Matrix/Charpoly/Zeta.lean#L79)
   by $x$. This accounts for C398. For a real symmetric matrix use Mathlib’s
   spectral theorem (C401) to derive
   $(A^n)_{ij}=\sum_k U_{ik}\lambda_k^n U_{jk}$ for an orthogonal diagonalization
   and every $n\ge0$. At zero the sum is $\delta_{ij}$.
   EC1, Corollaries 4.7.3–4.7.4, pp. 501–503.
   Axiom’s [transfer-matrix module](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/TransferMatrix.lean)
   imports differential-poset spectrum results. Neither DP nor DX is needed for this route.

3. **Displacement sets, C404–405.** For finite $S\subset\mathbb Z$, count permutations
   of $n$ positions with $\pi(i)-i\in S$. Prove their ordinary series rational over
   $\mathbb Q$, including the one empty permutation. For congruence modulo $n>0$,
   construct a polynomial $Q$ with $Q(0)=1$ such that the counts agree eventually
   with the coefficients of $-xQ'/Q$. Use overlapping windows of offsets, with
   injectivity of the shifted positions as the local test. For a positive bound $K$
   on pairwise differences in $S$, the cyclic construction works for $n>K$.
   With $S=\{-1,0,1\}$ the true counts at 1 and 2 are 1 and 2. The window trace gives
   3 and 5, so the exceptional prefix matters.
   EC1, Proposition 4.7.10, p. 507.
   [Axiom’s window construction and small cases](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/BandPermutation.lean#L813).

4. **Composition sums, C413–414.** For $k\ge2$ and $F_i(x)=\sum_{m\ge1}f_i(m)x^m$,
   sum over compositions $(n_1,\ldots,n_{s+k-1})$ of each positive $n$, with $s\ge0$,
   weighting each by $\prod_{j=1}^s\sum_{i=1}^k f_i(n_{j+i-1})$. Call the series $F$.
   Index $A$ by binary strings of length $k-1$. The transition $v\to w$ is forbidden
   if $v_{i+1}=1,w_i=0$ for some $1\le i\le k-2$. Otherwise take the Hadamard product
   of the $F_i$ with $v_{k-i+1}=0,w_{k-i}=1$, setting $v_k=0,w_0=1$.
   The empty Hadamard product here is $x/(1-x)$. Prove over a commutative ring

   $$
   F\det(I-A)=\mathrm{adj}(I-A)_{(1,\ldots,1),(0,\ldots,0)}.
   $$

   Each entry of $A$ has constant term zero. Thus only lengths at most $n$ contribute
   to degree $n$, which justifies summation at walk marker one. Over a field apply HD 2.2
   to prove rationality for rational inputs. Include $k=1$ by $F=F_1/(1-F_1)$
   and $k=0$ by the zero positive-degree series for Axiom’s empty family.
   EC1, Proposition 4.7.20, p. 521.
   [Axiom’s determinant proof](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/CompositionSum.lean#L494).

5. **Step sets, C551–552 and C590.** For $S\subseteq\mathbb N^2$, even
   infinite, fix endpoint and length first. All steps lie in the finite
   rectangle bounded by the endpoint. Summing by length gives
   $(1-z\sum_{(i,j)\in S}s^it^j)^{-1}$. Dropping $z$ is justified if
   $(0,0)\notin S$, since length is then at most the sum of the endpoint
   coordinates. This is the one-state version with a formal sum of edge
   weights. EC2, Proposition 6.3.7, p. 200. Axiom [`setOf_paths_finite`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/LatticePath/StepSetPath.lean#L35) and [`pathTotalGF_mul_one_sub`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/LatticePath/StepSetPath.lean#L332).

## Filing order and interfaces

After FD, WS and YP, file GL, the finite-field counts and SR independently.
File the RQ amendment with LE.
The next group can use ranks and flags for IB and LPt. EX can begin as soon as the
partition order is fixed. FR, PT and NS can proceed independently of EX.
Start TAI as soon as the insertion interface is agreed. TEN and PP have different
uses for it. File the companions when their interfaces with the other proposals
are settled. The arrows below indicate individual results consumed, so a late
application on the left need not delay the work on the right.

```mermaid
flowchart TD
  FD["ST with FD fibre profiles"] --> BR["BR weighted profiles"]
  BR --> EX["EX Bell coefficients"]
  WS["WS word statistics"] --> FF["FF flag counts"]
  WS --> LPt["LPt descent enumerators"]
  FF --> LPt
  GL["GL ranks and partitions"] --> IB["IB interval enumeration"]
  GL --> EX
  LPt --> SF5["SF quasisymmetric expansion"]
  GL --> LE["LE face intervals and Ehrhart"]
  RQ["SM with RQ rational reciprocity"] --> LE
  IB --> EX
  EX --> MO["MO partition formula"]
  DM["DM directed minor"] --> FR["LI with FR forest polynomial"]
  FR --> FO["FO Abel interpretation"]
  LI["LI word expansion"] --> PT
  BG["BG forest words"] --> PT["PT plane trees"]
  TM["TM circular codes"] --> PT
  SW["SW insertion"] --> TAI["TAI tableau algorithms"]
  TAI --> TEN["TEN descent and shape counts"]
  WS --> TEN
  SM6["SM two-row Dyck words"] --> TEN
  TAI --> PP["PP plane partitions"]
  SF["SF box theorem"] --> PP
  SF3["SF skew descent predicate"] --> TEN
  DP["DP commutator and ranks"] --> DX["DX operator series"]
  HD["HD rational Hadamard product"] --> WX["WX composition sums"]
```

## Amendments to file with the new subjects

Each group below is one proposed change to the roadmap repository. Edit the
host’s mathematical milestones, `Suggested.lean` statements and dependency
lists in the same submission as the consuming roadmap. Where an existing
statement already suffices, name it in the consumer’s prerequisites. The links
to main give the starting specifications. For the two COMB proposals BR and
FO the section numbers refer to the linked local texts.

1. **Occupancy and word statistics.** Extend [StirlingLahAndBellNumbers](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/StirlingLahAndBellNumbers/README.md)
   (ST) after §3.2 with FD. Keep `card_surjective_eq_factorial_mul_stirlingSecond`
   as the onto case. Factor any map through its image to obtain the count by
   image size. State the profile refinement first as a bijection with a partition
   of the source and an injection of its blocks into the target. In
   [BellPolynomialsAndRiordanArrays](Roadmaps/BellPolynomialsAndRiordanArrays/README.md)
   (BR, [#4358](https://github.com/TauCetiProject/TauCetiRoadmap/pull/4358))
   §4.2, apply `Finpartition.card_filter_map_card_parts_eq_bell` to that bijection
   to evaluate the product. BR imports ST. The proof in ST needs no Bell
   polynomials. ST §4.5 keeps the
   Eulerian–Stirling identity. WS proves that its permutation statistic gives
   the Eulerian numbers used there.

2. **Recurrences and lattice points.** Add RQ after §2.3 of
   [SymbolicMethodAndCombinatorialClasses](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymbolicMethodAndCombinatorialClasses/README.md) (SM). Put the two-sided
   finite-difference criterion there, adjacent to the polynomial case.
   Require separate conclusions for the eventual recurrence and the exact
   quasipolynomial so that LE can use the latter at zero. In
   [HadamardProductsAndDFiniteSeries](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md) (HD) §2.1 equate the least
   recurrence order valid from the start with the dimension of the shift
   span. Use the zero sequence as the order-zero case. A sequence supported
   only at index zero with nonzero value has eventual order zero and shift
   dimension one. In §2.2 add finite nonempty Hadamard products by induction
   from `Sequences.IsRational.hadamard`, with the positive-degree unit
   $x/(1-x)$ stated separately for WX. This last unit is for inputs with
   constant coefficient zero.

3. **Labelled forests and plane trees.** Extend
   [FormalLagrangeInversion](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/FormalLagrangeInversion/README.md) (LI) §§7.2–7.3 with FR. Prove the
   coefficient identity for a prescribed root set and derive the existing
   `mul_card_rootedForests_top` for $n>0$ by specializing the weights.
   For no roots and $n>0$ use the absence of a terminal root. For $n=0$
   handle the unique empty forest directly. In
   [FiniteOperatorCalculus](Roadmaps/FiniteOperatorCalculus/README.md)
   (FO, [#4385](https://github.com/TauCetiProject/TauCetiRoadmap/pull/4385))
   §5.4 add the forest interpretation of `abelPolynomial` at $z=-1$ as a
   corollary consuming FR. LI stays independent of FO. Promote the word
   reindexing after LI §5.2 to a named theorem. PT then specializes the tree
   and forest expansions to allowed degrees and proves the circular decoding
   and polygon correspondences.

4. **Incidence and substitution.** Use BR §6.4, `expRiordanArray_one_eq_eval_partialBell`.
   It already identifies the Bell matrix of a zero-constant series $f$ with
   the exponential Riordan array $[1,f]$ over a commutative $\mathbb Q$-algebra.
   EX identifies its
   lower-interval sum at fixed block count with that matrix entry. Thus BR’s
   `PowerSeries.eval_partialBell_subst` checks the multiplication order in EX.
   Keep the partition lattice out of the general series theorem.

5. **Tableaux and bounded arrays.** Amend
   [SymmetricFunctions](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md) (SF) in three places alongside LPt, TEN and PP.

   - In §5.2 factor the disjoint decomposition by linear extension out of
     the quasisymmetric expansion. Give LPt the finite labelled poset and
     the decomposition (C797). SF uses the single-word sum (C796) to
     turn this decomposition into the fundamental expansion (C798). Use the
     existing increasing convention. LPt never needs a quasisymmetric ring.
   - In §5.3 export the descent predicate on standard skew tableaux separately
     from Gessel’s expansion. TEN uses that predicate for both tableaux of
     a permutation. Add to SM §§6.3–6.4 the bijection from two-row standard
     tableaux to Dyck words and the equivalence of a row change from top to
     bottom with a peak. TEN identifies this local condition with SF’s
     descent predicate and deduces the Narayana refinement. Neither SM nor
     SF needs the counting results in TEN.
   - In §3.5 retain `sum_planePartition_mul_prod` on antitone maps
     `Fin a × Fin b → Fin (c + 1)`, with both sides multiplied through
     in $\mathbb Z[q]$. Name the rectangle-tableau equivalence and its size
     shift $b\binom a2$ for entries numbered from zero. PP proves that
     zero extension and restriction are inverse between this finite type and
     its own box-bounded arrays, preserving weight. This gives one proof of
     MacMahon’s formula and lets SF use §3.2 alone.

The cost of these amendments is coordination across files. The benefit is
concrete in the forest case. A reader starting with LI’s prescribed-root count
finds its weighted strengthening in the same section. The user of Abel
polynomials can obtain the interpretation without introducing a second forest
type. For each group check both directions of every claimed equivalence and
include the boundary cases in the host’s checks.

### Further amendments and shared results

Include the following amendments in the submission that first needs each result. References to section numbers in
this list identify the draft specifications to discuss with their authors.
The [statement register](#statement-register) expands the supplier abbreviations.

- **Formal series.** Give coefficientwise convergence (C003–004) to SM alongside
  S 1.1. Retain the arbitrary-denominator comparison in SM 2.1, the labelled
  operations and cycle indicator in EF 1.3–1.4 and 2.4, and the extension-field,
  differential and Puiseux work in HD and LP. Compare S 2.5–7 and 4.5–6,
  Flajolet and Sedgewick, pp. 103–104, and Kauers and Paule, p. 124.
  EC2, §5.1, pp. 1–8 and §6.1, pp. 174–182.
  HD 4.2 owns the bivariate rational diagonal over any field (EC2, Theorem
  6.3.3, p. 195). [Axiom’s proof via words](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/Diagonal.lean)
  can follow NS. The [direct proof](COMB/DFinite/Diagonal.lean) removes that dependency.
- **Order.** Keep Möbius signs and R-labels in MO, flag relations and affine
  span in EU and the finite-field method, general position and Shi arrangements
  in TA. Use GL’s ranks and EX’s partition intervals for the partition formula
  in MO. Prove the interval decomposition before any use of that formula in EX.
  EC1, §3.11, pp. 281–291 and Ardila, *Handbook*, pp. 108–109, supply the
  arrangement conventions.
- **Paths and graphs.** Send the grid specialization (C108) to
  [NonintersectingPathsAndLGV](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/NonintersectingPathsAndLGV/README.md).
  Prove the endpoint condition excluding all other matchings before removing
  signs (EC1, Theorem 2.7.1, p. 217). Retain the eigenvalue normalization and
  de Bruijn application with DM, including the fixed starting edge in BEST.
  EC2, §5.6, p. 55 and Ardila, *Handbook*, pp. 52–55.
- **Symmetric functions.** Retain SF 1.6–1.7 for kernels and finite bases,
  2.5 for Pieri, 3.6 for specializations, 4.8 for cycle indices and 5.6 for
  the symmetric image in quasisymmetric functions. Keep the finite box evaluation (C819) in SF §3.5
  with the conversion to finitely supported arrays in PP. Use S 7.11 and Comtet, p. 207, as tests on elementary and complete
  functions. Compare EC2, Theorem 7.19.4, p. 395 and Kung, Rota and Yan, p. 232
  for the complementary determinant viewpoint.
- **Appendix 2.** Retain the rational general linear group, determinant twists,
  restriction to the special linear group and model representation in CG.
  Let SW supply Schur–Weyl theory, CG supply character evaluation and SF §6
  own the wreath embedding and the characteristic of the induced character.
  Test plethysm on cycle indices before applying it to characters. EC2,
  Theorems A2.1.5 and A2.2.3, pp. 720 and 724. Bergeron, Labelle and Leroux,
  pp. 87 and 314, supply the weighted plethysm and wreath action examples.
  These examples cover the combinatorial input. The representation theorems
  require the additional hypotheses in Appendix 2.

Check the additional pending suppliers identified by #6060 at the point of use.
They include the [lattice of flats](https://github.com/TauCetiProject/TauCetiRoadmap/pull/5478),
[rational polyhedra](https://github.com/TauCetiProject/TauCetiRoadmap/pull/4685),
[block types](https://github.com/TauCetiProject/TauCetiRoadmap/pull/4358),
[finite general linear group classes](https://github.com/TauCetiProject/TauCetiRoadmap/pull/3027)
and [representation theory interfaces](https://github.com/TauCetiProject/TauCetiRoadmap/pull/5317).
A pending supplier is a coordination point. Its statements need a separate library check
before an implementation can import them.

## Conventions that affect reuse

- **Permutation cycles.** Mathlib’s `cycleType` suppresses fixed points. Stanley’s
  partition of $n$ includes them. At C008 and C653–655 insert $n$ minus the sum of the
  listed parts as the multiplicity of one before using the centralizer formula.
  The identity in degree three has partition $(1,1,1)$ and centralizer order six.
- **Incidence algebra.** C167–168 ask for equivalences over a ring. Mathlib’s inversion
  lemmas give implications. For the lower ideal converse use SM 1.4 and TauCeti’s
  `IncidenceAlgebra.sum_Iic_sum_Iic_mu_mul`. Check multiplication order, since Axiom
  places the Möbius factor on the right in C167. Its values are central by the interval
  recursion starting from one. C166 also needs restriction to an interval before
  `OrderIso.mu_map` applies.
- **P-partitions.** SF 5.2 uses increasing maps and injective labels, with strictness
  across label descents. Axiom’s `IsPOmegaPartition` in C304 uses decreasing maps
  and a bijective labelling. Replace labels by ranks, take the opposite poset **and**
  complement the ranks. For $s<t$ the inequality $\omega(t)<\omega(s)$ then picks
  exactly the same strict pairs. Opposite order alone interchanges the strict and weak
  cases on a two-element chain. C797 already uses the increasing convention.
- **Series.** C309 is the denominator-cleared recurrence without normalization.
  SM 2.1 on main assumes $Q(0)=1$. The version in #6060 adds the coefficient
  comparison for arbitrary $Q$, including $Q=0$ with zero numerator. Invert the denominator
  only under a unit hypothesis. In C554 compare the last nonzero recurrence coefficient
  and index origin with TauCeti’s `PowerSeries.isDFinite_iff_pRecursive`.
- **Words.** In C572 Axiom assumes a field and finite alphabet. the draft’s NC 3.6 asks for a
  commutative ring, so the field proof requires scrutiny, especially when solving a
  linear system. Use a unit constant matrix and check the zero ring separately.
  The reverse implication fails already over a field on an infinite alphabet. A two-state
  representation recognizes the series supported on all one-letter words, whereas
  a rational expression involves only finitely many letters (C591).
  EC2, Theorem 6.5.7, p. 217.
- **Tableaux.** At C717–718 sort the multiset of pairs of indices of a finite-support
  matrix into a biword. Identify the two row lists from TauCeti’s Knuth correspondence
  with tableaux of the same shape. Column sums give the insertion content, row sums the
  recording content. At C818 use the rational specialization of the more general
  [TauCeti hook-length theorem](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Young/HookLength/Formula.lean#L312)
  (EC2, Corollary 7.21.6, p. 412). No plane partition theorem is required.
- **Reverse plane partitions.** C820–821 give products. the draft’s PP 3.2 asks also for an
  invertible algorithm. EC2, Theorem 7.22.1 and the construction on pp. 416–417,
  start the path at the bottom of the leftmost occupied column and prefer a north step
  on positive equality. A path from column $b$ to row $a$ records $(a,b)$ and
  subtracts its hook length from the weight. The inverse needs a prescribed insertion
  order. Adding one to every cell of a weak filling multiplies its series by
  $q^{|\lambda|}$, including the empty shape.

## Evidence and scope

Printed pages for EC1 and EC2 throughout this proposal refer to the second editions.
[AxiomMath’s source manifest](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/formalization.yaml)
identifies its sources as the 2012 second edition of Volume 1 and the **1999 first edition**
of Volume 2, including both appendices. The JSON preserves Axiom’s source comments verbatim
apart from trimming. Their numbers and pages belong to that source, which can also use an
author’s pagination. For example, the hook-length formula is on printed p. 412 of EC2 here
and p. 376 in Axiom’s comment. The register uses stable declaration links to avoid depending
on page offsets.

### What the numbers measure

Axiom reports **910 definitions and results** represented by **957 challenge statements**.
C001 through C957 are positions in its
[comparator list](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/Comparator/comparator.json).
Each has a distinct [challenge declaration](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/Challenge/Basic.lean)
and a distinct source declaration. A single book result can have several parts. Conversely,
a challenge statement can be a definition unfolded, a witness or an auxiliary lemma.
The 957 declarations have 272 source modules. Of these declarations, 885 carry a direct
blueprint tag. An empty tag list is legitimate.

The fourteen new subjects and two companions take **485** C-numbers.
**445** go to other roadmaps, including amendments to those roadmaps and
the two open proposals DP and TM. **27** point directly to library results, 12 in
Mathlib and 15 in TauCeti. These figures measure where to start looking.
A roadmap may need another lemma, and a library result may require conversion or a
converse. Equivalence of the statements has not been checked in Lean for every pair.

For comparison, 500 declarations have their nearest draft match in the ten new
subjects of #6060 and 130 in its treatments of other roadmaps. Of the 500, ten go to ST under FD, sixteen to SM under RQ,
eight to LI under FR and three to SM and LGV (C003–004 and C108).
The remaining 463, the 21 operator, walk and forest-code references and
the decomposition C797 from SF on main give 485. The further sources of
comparison are 259 matches on
roadmap main, 11 in #3550, nine in #3904 and the 27 library references.

### Revisions and reuse

The following revisions distinguish library evidence from proposed work as of 14 December 2026.

- [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
  and [TauCeti d91980b](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0)
  are the COMB pins on Lean 4.36.0.
- [Roadmap main 7cf6c13](https://github.com/TauCetiProject/TauCetiRoadmap/tree/7cf6c13cf0d8e939fb5261c5a546db70c459368d)
  supplies existing specifications. The open branches are #6060 at `abb8baf`, #3550 at
  `a593cbb` and #3904 at `f01ad0d`. The register links the revisions directly. In particular,
  #6060 uses Lean 4.37.0-rc1 and TauCeti `f98bd9c`. Its Eulerian number module
  `Combinatorics/Enumerative/Eulerian.lean` illustrates a dependency absent at the COMB pin.
- [AxiomMath 21382f1](https://github.com/AxiomMath/EnumerativeCombinatorics/tree/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa)
  uses Lean 4.33.0. The challenge contains admissions by design. Follow the **proof** link
  to the corresponding library declaration. Axiom reports a kernel comparator check against
  the challenge. This inventory does not repeat that check.

Use Mathlib first, then TauCeti, then the supplier specification. For each new target, state
the mathematical result, the agreed objects and assumptions, and the conversion from Axiom’s
objects. Cite the proof module and declaration in a secondary provenance section. For an
actual port follow the [coordination and attribution guidance](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/README.md#porting-existing-work).
The extracted statements and comments in the inventory are copyright 2026 Colin Defant,
under the [Apache 2.0 license](LICENSE). No proof code is imported by this plan.

## Statement register

Each line starts with the **proposed owner**. The C-link opens Axiom’s proof of
the first declaration in the inclusive range. The next reference gives the
**comparison** section or library lemma. For DX, WX and FC it gives a milestone
here, with FC inside PT. Other section numbers belong to the linked roadmap.
For example, C064–072 go to ST via FD while the PS 6.1 link gives the draft
specification. C819 stays with SF 3.5. The register gives the host code
for amendments so all results proposed for an existing roadmap can be found together.
The comparison codes PS, GP, PB, QE, ES, NC and TB refer respectively to the
draft’s permutation, graded poset, P-partition, quasipolynomial, exponential
structure, noncommutative series and tableau subjects. FF, SR and PP retain
their subject codes. LGV denotes NonintersectingPathsAndLGV.

The other supplier codes are as follows.

- **M** Mathlib, **T** TauCeti, **DP** DifferentialPosets, **TM** TransferMatrixMethod.
- **CA** ClassicalArithmeticCompletion, **ST** StirlingLahAndBellNumbers,
  **QS** QSeriesPartitionsAndMockModularForms, **SM** SymbolicMethodAndCombinatorialClasses.
- **MO** MobiusFunctionsOfLattices, **EU** EulerianPosetsAndCdIndex,
  **TA** TuttePolynomialAndArrangements.
- **EF** ExponentialFormulaAndLabelledStructures, **LI** FormalLagrangeInversion,
  **BG** BienaymeGaltonWatsonTrees, **SP** SpanningTreesAndShortestPaths,
  **DM** DirectedMatrixTreeAndBEST.
- **HD** HadamardProductsAndDFiniteSeries, **LP** FormalLaurentPuiseux.
- **SW** RepresentationTheory/SchurWeyl, **SF** SymmetricFunctions,
  **CG** RepresentationTheory/ClassicalGroups.

The [inventory](Stanley-inventory.json) contains individual links for every
declaration. Use `proposal_code` and `proposed_owner` for this plan.
For FD, RQ and FR, `proposal_section` identifies the amendment within its host.
The fields `code`, `destination`, `section_or_lemma`, `source_status` and
`references` describe the comparison. The field `source_summary` preserves
Axiom’s wording and edition. Read the challenge file for ambient variables and
instances when using `lean_excerpt`. The 472 modules in `internal_imports`
record direct file imports, which can include material unused by a given proof.

For example, list the forest targets and their exact proof locations with

```sh
jq -r '.records[] | select(.proposal_section == "FR") |
  [.id, .axiom_declaration, .proof] | @tsv' Stanley-inventory.json
```

### Counting and matrices

- **YP** · [C001–002](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L482) · [PS 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L765) · Conjugate partitions and column counts
- **SM** · [C003–004](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PowerSeries/Basic.lean#L227) · [PS 0.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L135) · Coefficientwise convergence with discrete coefficients
- **ST** · [C005](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/LatticePath/UnitStep.lean#L84) · [PS 0.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L185) · Unit paths with prescribed content
- **WS** · [C006–007](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/CycleIndicator.lean#L452) · [PS 1.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L310) · Fundamental words and records
- **M** · [C008](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/CycleIndicator.lean#L597) · [M](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Centralizer.lean#L695) · Restore the fixed points suppressed by cycleType
- **EF** · [C009](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/CycleIndicator.lean#L657) · [EF 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialFormulaAndLabelledStructures/README.md#L343) · Permutation cycle indicator
- **ST** · [C010–011](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/StirlingFirst.lean#L266) · [ST 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/StirlingLahAndBellNumbers/README.md#L270) · Cycles and the rising factorial
- **WS** · [C012–013](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/StirlingFirst.lean#L347) · [PS 1.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L310) · Code zeros and records via the cycle count
- **WS** · [C014](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/Inversion.lean#L127) · [PS 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L257) · Inversion tables
- **T** · [C015](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/Inversion.lean#L163) · [T](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/GroupTheory/Perm/Poincare.lean#L38) · Convert Coxeter length to inversions
- **WS** · [C016](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/Inversion.lean#L142) · [PS 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L257) · Inverse permutation and inversion count
- **WS** · [C017](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/DescentSet.lean#L433) · [PS 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L361) · Descent containment
- **WS** · [C018–019](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/EulerianNumber.lean#L171) · [PS 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L404) · Strict and weak excedances
- **ST** · [C020](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/EulerianNumber.lean#L200) · [ST 4.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/StirlingLahAndBellNumbers/README.md#L471) · Check the shift and the constant term at degree zero
- **WS** · [C021](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/EulerianNumber.lean#L343) · [PS 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L404) · Eulerian generating series
- **WS** · [C022–026](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/MajorIndex.lean#L640) · [PS 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L445) · Major index and joint distributions
- **WS** · [C027–031](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L29) · [PS 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L480) · Compatible functions and specialization
- **WS** · [C032](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/PatternAvoidance.lean#L1159) · [PS 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L589) · Inversions on avoiding permutations
- **WS** · [C033–035](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/IncreasingTree.lean#L430) · [PS 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L528) · Increasing binary trees
- **WS** · [C036–038](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/IncreasingTree.lean#L705) · [PS 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L563) · Increasing rooted trees
- **CA** · [C039](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/EulerNumber.lean#L608) · [CA 2.30](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/ClassicalArithmeticCompletion/README.md#L3124) · Secant and tangent series
- **WS** · [C040–044](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/FlipEquivalence.lean#L558) · [PS 4.1–4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L633) · Flip classes and permutation cd-index
- **WS** · [C045](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/QBinomial.lean#L530) · [PS 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L720) · Inversions of multiset words
- **FF** · [C046](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/SubspaceCount.lean#L115) · [FF 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/MatricesOverFiniteFields/README.md#L110) · Gaussian subspace counts
- **QS** · [C047](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/Basic.lean#L265) · [QS 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/QSeriesPartitionsAndMockModularForms/README.md#L307) · Rectangle partitions and Gaussian coefficients
- **YP** · [C048–051](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/Restricted.lean#L225) · [PS 5.2–5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L765) · Multiplicity restrictions and conjugation
- **M** · [C052](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/Restricted.lean#L1014) · [M](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Enumerative/Partition/Glaisher.lean#L159) · Reverse the equality and identify the partition predicates
- **QS** · [C053](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/DurfeeSquare.lean#L277) · [QS 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/QSeriesPartitionsAndMockModularForms/README.md#L210) · Euler expansion with a length marker
- **YP** · [C054](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/DurfeeSquare.lean#L723) · [PS 5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L798) · Two-variable Durfee square identity
- **QS** · [C055](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/QExponential.lean#L297) · [QS 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/QSeriesPartitionsAndMockModularForms/README.md#L210) · Distinct parts with a length marker
- **M** · [C056](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/Pentagonal.lean#L32) · [M](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Enumerative/Pentagonal/PowerSeries.lean#L145) · Expand pentagonalSeries by pentagonalSeries_eq_tsum
- **ST** · [C057–058](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Counting/SetPartition.lean#L841) · [ST 1.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/StirlingLahAndBellNumbers/README.md#L172) · Stirling inversion
- **SM** · [C059](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Counting/FiniteDifference.lean#L167) · [PS 6.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L884) · Vanishing iterated differences on all integers
- **CA** · [C060](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Counting/FiniteDifference.lean#L178) · [CA 3.38](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/ClassicalArithmeticCompletion/README.md#L5896) · Gregory–Newton expansion on integer arguments
- **ST** · [C061](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Counting/FiniteDifference.lean#L213) · [ST 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/StirlingLahAndBellNumbers/README.md#L320) · Finite differences of powers via surjections
- **CA** · [C062](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Counting/FiniteDifference.lean#L234) · [CA 3.43–3.57](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/ClassicalArithmeticCompletion/README.md#L6009) · Integer values via initial differences
- **ST** · [C063](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Counting/SetPartition.lean#L740) · [ST 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/StirlingLahAndBellNumbers/README.md#L320) · Surjections
- **ST** · [C064–072](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Counting/TwelvefoldWay.lean#L142) · [PS 6.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PermutationStatistics/README.md#L849) · Orbits under relabelling balls and boxes
- **M** · [C073](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/GeneralLinearGroup.lean#L77) · [M](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Card.lean#L122) · Factor the product into a power and a q-factorial
- **FF** · [C074–075](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/OrbitType.lean#L799) · [FF 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/MatricesOverFiniteFields/README.md#L348) · Similarity classes and their series
- **FF** · [C076](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/CycleIndicator.lean#L681) · [FF 3.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/MatricesOverFiniteFields/README.md#L491) · Matrix cycle index
- **FF** · [C077](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/CycleIndicator.lean#L741) · [FF 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/MatricesOverFiniteFields/README.md#L464) · Scalar primary type
- **FF** · [C078](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/Diagonalizable.lean#L292) · [FF 3.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/MatricesOverFiniteFields/README.md#L519) · Diagonalizable endomorphisms
- **FF** · [C079](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/CentralizerCount.lean#L53) · [FF 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/MatricesOverFiniteFields/README.md#L464) · Primary centralizers
- **FF** · [C080](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/CentralizerCount.lean#L218) · [FF 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/MatricesOverFiniteFields/README.md#L421) · Hall identity
- **FF** · [C081–083](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/CentralizerCount.lean#L288) · [FF 3.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/MatricesOverFiniteFields/README.md#L538) · Specializations and nilpotents
- **FF** · [C084](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/BruhatDecomposition.lean#L477) · [FF 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/MatricesOverFiniteFields/README.md#L138) · Complete flags
- **FF** · [C085–086](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/FiniteFieldMatrix/GeneralLinearGroup.lean#L125) · [FF 1.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/MatricesOverFiniteFields/README.md#L250) · Trace zero counts

### Sieve methods

- **SM** · [C087](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/Basic.lean#L98) · [SM 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymbolicMethodAndCombinatorialClasses/README.md#L89) · Superset inversion
- **SR** · [C088](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/Basic.lean#L315) · [SR 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SieveMethodsAndRookTheory/README.md#L170) · Symmetric sieve
- **SR** · [C089](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/Determinant.lean#L168) · [SR 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SieveMethodsAndRookTheory/README.md#L212) · Hessenberg determinant
- **SR** · [C090–091](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/RookPolynomial.lean#L313) · [SR 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SieveMethodsAndRookTheory/README.md#L451) · Hit polynomial
- **SR** · [C092–095](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/Menage.lean#L436) · [SR 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SieveMethodsAndRookTheory/README.md#L478) · Circular exclusions and ménage
- **SR** · [C096–097](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/FerrersBoard.lean#L231) · [SR 3.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SieveMethodsAndRookTheory/README.md#L519) · Ferrers factorization
- **SR** · [C098–100](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/FerrersBoard.lean#L317) · [SR 3.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SieveMethodsAndRookTheory/README.md#L567) · Rook equivalence
- **YP** · [C101–103](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/UnimodalSequence.lean#L299) · [SR 4.1–4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SieveMethodsAndRookTheory/README.md#L614) · Unimodal sequences and V-partitions
- **SR** · [C104–105](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/SignReversingInvolution.lean#L186) · [SR 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SieveMethodsAndRookTheory/README.md#L319) · Cancellation
- **SR** · [C106–107](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/InclusionExclusion/InvolutionPrinciple.lean#L138) · [SR 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SieveMethodsAndRookTheory/README.md#L362) · Involution principle
- **LGV** · [C108](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/LatticePath/LindstromGesselViennot.lean#L245) · [SR 5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SieveMethodsAndRookTheory/README.md#L831) · Grid specialization of NonintersectingPathsAndLGV

### Order and arrangements

- **GL** · [C109–113](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L1259) · [GP 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L381) · Span closure on a vector configuration
- **TA** · [C114–120](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L1475) · [TA 3.1–3.8](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TuttePolynomialAndArrangements/README.md#L295) · Affine and integral arrangement infrastructure
- **IB** · [C121](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L2098) · [PB 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L457) · Finite intervals of the infinite subspace example
- **IB** · [C122–124](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L2132) · [PB 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L423) · Rank-selected intervals
- **GL** · [C125–129](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Basic.lean#L135) · [GP 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L100) · Covers and rank
- **GL** · [C130](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/OrderIdeal.lean#L59) · [GP 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L412) · Antichains and ideals
- **GL** · [C131–132](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/RankExamples.lean#L351) · [GP 1.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L239) · Rank as dimension
- **GL** · [C133](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Graded.lean#L534) · [GP 1.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L264) · Product grading
- **GL** · [C134](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Lattice/Flats.lean#L244) · [GP 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L381) · Geometric lattice of flats
- **GL** · [C135–141](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Lattice/Basic.lean#L374) · [GP 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L295) · Lattice and modularity criteria
- **GL** · [C142](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Lattice/Basic.lean#L710) · [GP 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L324) · Relative complements
- **GL** · [C143](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Lattice/Basic.lean#L756) · [GP 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L295) · Modular subspace lattice
- **GL** · [C144–150](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Lattice/Distributive.lean#L57) · [GP 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L412) · Distributive representation including finitary ideals
- **GL** · [C151–153](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Lattice/Distributive.lean#L223) · [GP 1.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L239) · Covers of ideals
- **GL** · [C154–157](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/LinearExtension.lean#L130) · [GP 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L439) · Chains and order maps
- **IB** · [C158–160](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/Basic.lean#L125) · [GP 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L468) · Units and interval transport
- **IB** · [C161–165](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/Basic.lean#L343) · [GP 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L493) · Incidence powers and chain counts
- **T** · [C166](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/MoebiusInversion.lean#L111) · [T](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Enumerative/IncidenceAlgebra.lean#L50) · Restrict to the interval and transport endpoints
- **M** · [C167](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/MoebiusInversion.lean#L142) · [M](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Enumerative/IncidenceAlgebra.lean#L576) · Forward implication only here. Use SymbolicMethodAndCombinatorialClasses 1.4 for the converse
- **M** · [C168](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/MoebiusInversion.lean#L172) · [M](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Enumerative/IncidenceAlgebra.lean#L540) · Forward implication here. Dualize the lower ideal converse
- **M** · [C169](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/MoebiusComputation.lean#L94) · [M](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Enumerative/IncidenceAlgebra.lean#L650) · Evaluate the product at a pair of endpoints
- **IB** · [C170–171](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/MoebiusComputation.lean#L137) · [GP 4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L516) · Boolean intervals
- **EU** · [C172](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/MoebiusComputation.lean#L206) · [EU 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/EulerianPosetsAndCdIndex/README.md#L130) · Boolean Eulerian example
- **IB** · [C173–174](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/OrderComplex.lean#L71) · [GP 4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L516) · Alternating chain counts
- **IB** · [C175](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/OrderComplex.lean#L288) · [GP 4.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L540) · Order complex
- **IB** · [C176](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/MoebiusAlgebra.lean#L180) · [GP 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L591) · Möbius algebra
- **T** · [C177](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/MoebiusAlgebra.lean#L220) · [T](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Enumerative/IncidenceAlgebra.lean#L99) · Apply the order dual for the meet form
- **IB** · [C178–179](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/MoebiusAlgebra.lean#L309) · [GP 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L613) · Crosscut formulas
- **MO** · [C180–181](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/MoebiusAlgebra.lean#L344) · [MO 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/MobiusFunctionsOfLattices/README.md#L349) · Vanishing and its dual
- **MO** · [C182](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/SemimodularMoebius.lean#L314) · [MO 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/MobiusFunctionsOfLattices/README.md#L201) · Rota sign theorem
- **TA** · [C183–184](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/HyperplaneArrangement/CharPoly.lean#L141) · [TA 3.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TuttePolynomialAndArrangements/README.md#L450) · Geometric intervals
- **TA** · [C185–186](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/HyperplaneArrangement/CharPoly.lean#L377) · [TA 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TuttePolynomialAndArrangements/README.md#L346) · Central subfamilies and deletion–restriction
- **TA** · [C187–189](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/HyperplaneArrangement/FiniteField.lean#L353) · [TA 3.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TuttePolynomialAndArrangements/README.md#L486) · Good reduction and point counts
- **TA** · [C190–193](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/HyperplaneArrangement/Shi.lean#L141) · [TA 3.8](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TuttePolynomialAndArrangements/README.md#L540) · Shi arrangement
- **TA** · [C194](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/HyperplaneArrangement/DeletionRestriction.lean#L479) · [TA 3.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TuttePolynomialAndArrangements/README.md#L427) · General position
- **TA** · [C195–199](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/HyperplaneArrangement/Regions.lean#L624) · [TA 3.2–3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TuttePolynomialAndArrangements/README.md#L346) · Regions and relatively bounded regions
- **TA** · [C200–202](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/HyperplaneArrangement/Regions.lean#L1178) · [TA 3.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TuttePolynomialAndArrangements/README.md#L427) · General position counts
- **IB** · [C203–209](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/ZetaPolynomial.lean#L332) · [PB 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L117) · Zeta polynomial beyond bounded intervals
- **EU** · [C210–213](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/ZetaPolynomial.lean#L626) · [EU 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/EulerianPosetsAndCdIndex/README.md#L78) · Incidence powers and zeta values
- **IB** · [C214](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/ZetaPolynomial.lean#L701) · [PB 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L117) · Boolean example
- **LPt** · [C215–218](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/RankSelection.lean#L126) · [PB 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L170) · Flag transforms using EulerianPosetsAndCdIndex
- **LPt** · [C219–220](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/RankSelection.lean#L453) · [PB 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L207) · Linear extension words
- **LPt** · [C221](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/RankSelection.lean#L728) · [PB 1.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L235) · Subspace flags
- **MO** · [C222–224](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/RLabeling.lean#L452) · [MO 6.1–6.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/MobiusFunctionsOfLattices/README.md#L420) · R-labelings and ideals
- **SF** · [C225](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/GeneratingFunction.lean#L47) · [SF 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L962) · Reverse both order and labels to preserve strict pairs
- **LPt** · [C226–229](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/GeneratingFunction.lean#L303) · [PB 2.1–2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L268) · Compatible cones and specializations
- **LPt** · [C230–239](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/NaturalLabeling.lean#L168) · [PB 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L375) · Natural labels and chain criteria
- **LPt** · [C240–243](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/Reciprocity.lean#L193) · [PB 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L337) · Complementary labelling reciprocity
- **LPt** · [C244–245](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/Reciprocity.lean#L684) · [PB 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L337) · Polynomial series under inversion
- **LPt** · [C246](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/Reciprocity.lean#L794) · [PB 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L337) · Order polynomial reciprocity
- **EU** · [C247](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Eulerian/EulerianPoset.lean#L208) · [EU 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/EulerianPosetsAndCdIndex/README.md#L130) · Eulerian reciprocity
- **EU** · [C248–249](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Eulerian/EulerianPoset.lean#L232) · [EU 2.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/EulerianPosetsAndCdIndex/README.md#L304) · Simplicial intervals
- **EU** · [C250–252](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Eulerian/EulerianPoset.lean#L265) · [EU 2.3–2.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/EulerianPosetsAndCdIndex/README.md#L198) · Möbius functions of subposets
- **EU** · [C253](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Eulerian/EulerianPoset.lean#L386) · [EU 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/EulerianPosetsAndCdIndex/README.md#L355) · Complement symmetry
- **EU** · [C254](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Eulerian/EulerianPoset.lean#L653) · [EU 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/EulerianPosetsAndCdIndex/README.md#L221) · Toric symmetry
- **EU** · [C255–256](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Eulerian/CDIndex.lean#L679) · [EU 3.1–3.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/EulerianPosetsAndCdIndex/README.md#L283) · cd-index and linear span
- **EU** · [C257](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Eulerian/FlagHSpan.lean#L612) · [EU 3.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/EulerianPosetsAndCdIndex/README.md#L480) · Affine span
- **IB** · [C258–263](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/BinomialPoset.lean#L175) · [PB 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L423) · Binomial intervals and factorial functions
- **IB** · [C264](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/BinomialPoset.lean#L741) · [PB 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L457) · Veronese construction
- **IB** · [C265–269](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/BinomialPoset.lean#L849) · [PB 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L492) · Reduced incidence algebra
- **IB** · [C270–271](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/BinomialPoset.lean#L1089) · [PB 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L457) · Subspace example
- **IB** · [C272–275](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/IncidenceAlgebra/RankSelectedMoebius.lean#L294) · [PB 3.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L552) · Periodic descents and rank selection
- **TAI** · [C276–279](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Promotion/PromotionEvacuation.lean#L176) · [PB 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L605) · Operator words
- **TAI** · [C280–282](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Promotion/PromotionEvacuation.lean#L448) · [PB 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L635) · Promotion and evacuation
- **DP** · [C283–284](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/Examples.lean#L171) · [DP 4.1–4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/a593cbb409d26bcbe602f9b566a1f74115684c91/TauCetiRoadmap/DifferentialPosets/README.md#L346) · Products and Young diagrams
- **DP** · [C285–286](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/UpDownOperator.lean#L222) · [DP 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/a593cbb409d26bcbe602f9b566a1f74115684c91/TauCetiRoadmap/DifferentialPosets/README.md#L91) · Commutator and constant vector
- **DP** · [C287–288](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/UpDownOperator.lean#L256) · [DP 2.2–2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/a593cbb409d26bcbe602f9b566a1f74115684c91/TauCetiRoadmap/DifferentialPosets/README.md#L159) · Saturated chain interpretation
- **DX** · [C289–291](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/UpDownOperator.lean#L538) · **DX 1** · Normal ordering over a rational algebra
- **DP** · [C292](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/Spectrum.lean#L462) · [DP 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/a593cbb409d26bcbe602f9b566a1f74115684c91/TauCetiRoadmap/DifferentialPosets/README.md#L287) · Two-level characteristic polynomial
- **DX** · [C293](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/Spectrum.lean#L682) · **DX 4** · Upper-level trace for positive even powers
- **DP** · [C294–295](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/HasseWalks.lean#L404) · [DP 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/a593cbb409d26bcbe602f9b566a1f74115684c91/TauCetiRoadmap/DifferentialPosets/README.md#L159) · Closed walks at the minimum
- **DP** · [C296](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/HasseWalks.lean#L489) · [DP 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/a593cbb409d26bcbe602f9b566a1f74115684c91/TauCetiRoadmap/DifferentialPosets/README.md#L205) · Chain square sum
- **DX** · [C297–299](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/HasseWalks.lean#L533) · **DX 2** · Exponential action on the all-ones vector
- **DX** · [C300](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/HasseWalks.lean#L671) · **DX 3** · Convert the chain count of DifferentialPosets 2.4 to an EGF
- **DX** · [C301](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/HasseWalks.lean#L683) · **DX 3** · All walks from the minimum
- **DX** · [C302](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Poset/Differential/HasseWalks.lean#L810) · **DX 4** · Bivariate chain enumerator
- **MO** · [C303](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L42) · [MO 6.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/MobiusFunctionsOfLattices/README.md#L420) · R-labeling predicate
- **LPt** · [C304](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L49) · [PB 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L268) · Transport decreasing maps by reversing both order and labels
- **IB** · [C305](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L64) · [PB 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PPartitionsAndBinomialPosets/README.md#L423) · Binomial predicate
- **DP** · [C306](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L74) · [DP 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/a593cbb409d26bcbe602f9b566a1f74115684c91/TauCetiRoadmap/DifferentialPosets/README.md#L91) · Differential predicate
- **IB** · [C307](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L57) · [GP 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/GradedPosetsAndGeometricLattices/README.md#L591) · Möbius algebra carrier

### Rational series and polyhedra

- **SM** · [C308](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L2699) · [QE 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L108) · Inversion in rational functions
- **SM** · [C309](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/Basic.lean#L225) · [SM 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymbolicMethodAndCombinatorialClasses/README.md#L234) · Extend the normalized recurrence to arbitrary constant term
- **SM** · [C310–311](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/ExpPolySum.lean#L164) · [SM 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymbolicMethodAndCombinatorialClasses/README.md#L272) · Exponential polynomial representation and uniqueness
- **SM** · [C312–313](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/MinimalRecurrence.lean#L293) · [QE 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L218) · Minimal recurrence
- **SM** · [C314–317](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/ExceptionalSet.lean#L93) · [QE 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L218) · Exceptional polynomial part
- **SM** · [C318–321](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/Reciprocity.lean#L198) · [QE 1.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L258) · Expansions at zero and infinity
- **HD** · [C322–324](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/Hadamard.lean#L42) · [HD 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L199) · Rational series operations
- **HD** · [C325](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/Hadamard.lean#L259) · [HD 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L236) · Rational Hadamard product
- **SM** · [C326–327](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/PolynomialFunction.lean#L164) · [SM 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymbolicMethodAndCombinatorialClasses/README.md#L288) · Polynomial sequences
- **SM** · [C328–331](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/RationalSeries/Quasipolynomial.lean#L239) · [QE 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L342) · Period and roots of unity
- **LE** · [C332–334](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/SolutionMonoid.lean#L133) · [QE 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L500) · Slack variables and cones
- **LE** · [C335](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/PointedCone.lean#L902) · [QE 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L427) · Triangulation
- **LE** · [C336–339](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/TriangulationPoset.lean#L495) · [QE 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L460) · Face intervals and boundary
- **LE** · [C340–344](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/TriangulationDecomposition.lean#L142) · [QE 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L535) · Decomposition into lattice points
- **LE** · [C345–353](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/SimplicialMonoid.lean#L78) · [QE 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L566) · Fundamental parallelepipeds
- **LE** · [C354–358](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/SimplicialMonoid.lean#L785) · [QE 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L608) · Completely fundamental generators
- **LE** · [C359–364](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/CompletelyFundamental.lean#L699) · [QE 6.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L655) · Rational presentations and reciprocity
- **LE** · [C365–370](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/SolutionReciprocity.lean#L322) · [QE 6.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L680) · Positive grading and specialization
- **LE** · [C371–372](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/MagicSquare.lean#L232) · [QE 8.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L901) · Ordinary and symmetric Birkhoff vertices
- **LE** · [C373–378](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/BirkhoffPolytope.lean#L1002) · [QE 8.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L925) · Magic counts
- **LE** · [C379–381](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/RationalPolytope.lean#L644) · [QE 7.1–7.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L720) · Homogenization
- **LE** · [C382–387](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/EhrhartQuasipolynomial.lean#L62) · [QE 7.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L801) · Ehrhart reciprocity and poles
- **LE** · [C388–394](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Polyhedral/EhrhartQuasipolynomial.lean#L226) · [QE 7.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/QuasipolynomialsAndEhrhartTheory/README.md#L833) · Lattice chart and leading coefficient
- **WX** · [C395–397](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/TransferMatrix.lean#L60) · **WX 1** · Weighted walks and resolvents
- **T** · [C398](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/TransferMatrix.lean#L327) · [T](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/LinearAlgebra/Matrix/Charpoly/Zeta.lean#L79) · Multiply by X and identify traces with weighted closed walks
- **WX** · [C399–400](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/TransferMatrix.lean#L390) · **WX 2** · Entrywise power formulas
- **M** · [C401](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/TransferMatrix.lean#L404) · [M](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/Spectrum.lean#L143) · Specialize to real symmetric matrices
- **TM** · [C402–403](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/AvoidingWords.lean#L348) · [TM 2.1–2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/f01ad0d9bdc155fa0078be2997b28bf978499044/TauCetiRoadmap/TransferMatrixMethod/README.md#L105) · Avoidance and cyclic traces
- **WX** · [C404–405](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/BandPermutation.lean#L832) · **WX 3** · Bounded displacements
- **TM** · [C406–408](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/VeryPureMonoid.lean#L423) · [TM 4.1–4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/f01ad0d9bdc155fa0078be2997b28bf978499044/TauCetiRoadmap/TransferMatrixMethod/README.md#L379) · Unique decoding and very purity
- **TM** · [C409](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/VeryPureMonoid.lean#L543) · [TM 4.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/f01ad0d9bdc155fa0078be2997b28bf978499044/TauCetiRoadmap/TransferMatrixMethod/README.md#L485) · Very pure circular series
- **TM** · [C410–411](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/VeryPureMonoid.lean#L560) · [TM 4.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/f01ad0d9bdc155fa0078be2997b28bf978499044/TauCetiRoadmap/TransferMatrixMethod/README.md#L485) · Derive logarithmic derivative and exponential forms
- **TM** · [C412](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/VeryPureMonoid.lean#L600) · [TM 4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/f01ad0d9bdc155fa0078be2997b28bf978499044/TauCetiRoadmap/TransferMatrixMethod/README.md#L442) · Count distinct conjugates
- **WX** · [C413–414](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/CompositionSum.lean#L494) · **WX 4** · Window weights on compositions

### Composition and trees

- **LI** · [C415](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L3365) · [ES 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L316) · Parent map extensionality
- **SM** · [C416–417](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/OrderedPartitionSum.lean#L54) · [SM 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymbolicMethodAndCombinatorialClasses/README.md#L111) · Subset convolution and finite products
- **SM** · [C418](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/CompositionalFormula.lean#L336) · [SM 4.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymbolicMethodAndCombinatorialClasses/README.md#L622) · Composition with unrestricted outer constant
- **EF** · [C419](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/CompositionalFormula.lean#L350) · [EF 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/ExponentialFormulaAndLabelledStructures/README.md#L68) · Exponential formula
- **EF** · [C420–421](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PowerSeries/EGFOperations.lean#L157) · [EF 1.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialFormulaAndLabelledStructures/README.md#L191) · Two derivative recurrences
- **EF** · [C422–423](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/PermutationFormula.lean#L288) · [EF 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialFormulaAndLabelledStructures/README.md#L343) · Weights on cycles
- **EX** · [C424](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/PartitionLatticeInterval.lean#L297) · [ES 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L98) · Upper intervals of partitions
- **EX** · [C425–428](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/MultiplicativeFunction.lean#L267) · [ES 2.1–2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L204) · Multiplicative incidence functions and composition
- **EF** · [C429–432](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PowerSeries/EGFOperations.lean#L66) · [EF 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialFormulaAndLabelledStructures/README.md#L163) · EGF operations
- **LI** · [C433–435](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/RootedTreeEGF.lean#L133) · [ES 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L415) · Identify rooted tree EGF with the tree function
- **LI** · [C436–439](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/PlantedForestCount.lean#L39) · [LI 7.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/FormalLagrangeInversion/README.md#L798) · Prescribed roots then choose the root set
- **SP** · [C440](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/LabeledTree.lean#L109) · [SP 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SpanningTreesAndShortestPaths/README.md#L768) · Cayley on labelled vertices
- **LI** · [C441](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/PlantedForestCount.lean#L109) · [ES 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L316) · Adjoin one root
- **LI** · [C442–444](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/DegreeSequence.lean#L140) · [ES 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L369) · Degree enumerator
- **PT** · [C445–446](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/PlaneForestWord.lean#L421) · **FC 1–2** · Very purity of the tree code and rotations of nonempty forest words
- **BG** · [C447–448](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/PlaneForestWord.lean#L559) · [BG 2.1–2.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/BienaymeGaltonWatsonTrees/README.md#L310) · Ordered forests by type
- **EX** · [C449–451](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PowerSeries/CompositionalInverse.lean#L109) · [ES 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L250) · Composition inverse laws
- **LI** · [C452–453](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PowerSeries/LagrangeInversion.lean#L70) · [LI 4.1–4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/FormalLagrangeInversion/README.md#L324) · Ordinary inversion
- **LI** · [C454–455](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PowerSeries/LagrangeInversion.lean#L149) · [LI 4.5–4.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/FormalLagrangeInversion/README.md#L452) · Laurent inversion
- **EX** · [C456](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L90) · [ES 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L456) · Exponential structure axioms
- **EX** · [C457–459](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/RPartition.lean#L549) · [ES 4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L549) · Matched partitions
- **EX** · [C460–462](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/ExponentialStructureFormula.lean#L128) · [ES 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L514) · Denominator series
- **EX** · [C463–466](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/LineSumIrreducible.lean#L365) · [ES 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L633) · Irreducible matrices with given margins
- **EX** · [C467–469](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/LineSumTwo.lean#L340) · [ES 5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L665) · Line sum two
- **DM** · [C470](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/Eulerian.lean#L386) · [DM 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L355) · Directed Euler criterion
- **DM** · [C471](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/BEST.lean#L332) · [DM 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L400) · BEST with starting edge fixed
- **DM** · [C472](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/BEST.lean#L382) · [DM 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L229) · Balanced arborescences
- **DM** · [C473](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/MatrixTree.lean#L732) · [DM 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L163) · Directed cofactor
- **DM** · [C474–476](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/LaplacianEigenvalues.lean#L90) · [DM 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L263) · Eigenvalue form and normalization
- **DM** · [C477–478](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/LaplacianEigenvalues.lean#L272) · [DM 5.1–5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L437) · BEST via determinant and eigenvalues
- **DM** · [C479](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/GraphMatrixTree.lean#L432) · [DM 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L229) · Parallel edges as symmetric multiplicities
- **DM** · [C480](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/GraphMatrixTree.lean#L447) · [DM 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L263) · Multigraph eigenvalue product
- **DM** · [C481–485](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/DeBruijnGraph.lean#L30) · [DM 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L441) · De Bruijn tours
- **DM** · [C486](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/DeBruijnSequence.lean#L623) · [DM 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L478) · Zero-word normalization
- **DM** · [C487](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/DeBruijnSequence.lean#L677) · [DM 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L441) · All marked starts
- **EX** · [C488–489](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/MultiplicativeFunction.lean#L594) · [ES 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L204) · Multiplicative examples
- **LI** · [C490](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PowerSeries/LagrangeInversion.lean#L110) · [LI 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/FormalLagrangeInversion/README.md#L324) · Solution operator
- **LI** · [C491](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PowerSeries/CompositionalInverse.lean#L101) · [LI 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/FormalLagrangeInversion/README.md#L359) · Inverse substitution
- **EX** · [C492–495](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/ExponentialFormula/ExponentialStructure.lean#L424) · [ES 1.3–4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/ExponentialStructuresAndPartitionLattice/README.md#L169) · Existence of types and interval factors
- **DM** · [C496–497](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/DeBruijnGraph.lean#L117) · [DM 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L441) · Balanced connected de Bruijn digraph
- **DM** · [C498](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Digraph/GraphMatrixTree.lean#L537) · [DM 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/DirectedMatrixTreeAndBEST/README.md#L355) · Complete graph conversion

### Algebraic and word series

- **NS** · [C499–514](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L3938) · [NC 3.1–3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L331) · Word cuts and convolution ring laws
- **LP** · [C515–516](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L4240) · [LP 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/FormalLaurentPuiseux/README.md#L551) · Exponent embedding
- **HD** · [C517–521](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/Basic.lean#L41) · [HD 3.1–3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L308) · Algebraic degree and fraction field
- **LP** · [C522–524](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/Puiseux/IsAlgClosed.lean#L109) · [LP 5.3–5.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/FormalLaurentPuiseux/README.md#L742) · Newton–Puiseux and algebraic closure
- **LP** · [C525–527](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/Conjugates.lean#L211) · [LP 6.7](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/FormalLaurentPuiseux/README.md#L957) · Minimal denominator and conjugates
- **LP** · [C528–529](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/Conjugates.lean#L335) · [LP 5.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/FormalLaurentPuiseux/README.md#L786) · Nonnegative roots
- **HD** · [C530](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/Hadamard.lean#L484) · [HD 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L360) · Rational times algebraic
- **HD** · [C531](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/Hadamard.lean#L364) · [HD 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L367) · Derivative in the simple extension
- **NS** · [C532–533](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/EvalOne.lean#L830) · [NC 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L705) · Specialization with summable fibers
- **PT** · [C534–537](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/PlaneSTree.lean#L203) · [NC 1.1–1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L117) · Degree sets and bracketings
- **PT** · [C538](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/Dissection/Bijection.lean#L344) · [NC 1.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L239) · Dissections
- **LI** · [C539–540](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/PlaneSTree.lean#L335) · [LI 7.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/FormalLagrangeInversion/README.md#L722) · Match full arity trees with Fuss–Catalan coefficients using NC 1.1
- **PT** · [C541–545](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/Catalan.lean#L428) · [NC 1.1–1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L117) · Binary trees and Catalan models
- **PT** · [C546](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/Dissection/Bijection.lean#L411) · [NC 1.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L239) · Polygon triangulations
- **PT** · [C547](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/PlaneSTreeGF.lean#L398) · [NC 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L195) · Bivariate tree series
- **HD** · [C548](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/RationalMvSeries.lean#L122) · [HD 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L153) · Coefficient of a diagonal
- **HD** · [C549](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/RationalMvSeries.lean#L91) · [HD 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L255) · Unit denominator
- **HD** · [C550](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/Diagonal.lean#L118) · [HD 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L391) · Algebraicity over any field
- **WX** · [C551–552](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/LatticePath/StepSetPath.lean#L300) · [NC 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L295) · Step-set path series
- **HD** · [C553](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/DFinite.lean#L225) · [HD 5.2–5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L603) · Differential criteria
- **T** · [C554](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/DFinite.lean#L531) · [T](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/RingTheory/PowerSeries/DFinite/Basic.lean#L605) · Align the last nonzero recurrence coefficient
- **HD** · [C555](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/DFinite.lean#L553) · [HD 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L459) · Finite modification
- **HD** · [C556–558](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/DFiniteOfAlgebraic.lean#L579) · [HD 6.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L635) · Order bounds from algebraic degree
- **HD** · [C559–560](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/DFinite.lean#L589) · [HD 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L547) · Linear and product closure
- **HD** · [C561](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/DFiniteOfAlgebraic.lean#L822) · [HD 6.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L671) · Algebraic substitution
- **HD** · [C562–563](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/PRecursiveProduct.lean#L284) · [HD 6.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L614) · P-recursive product and D-finite Hadamard product
- **NS** · [C564–565](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L123) · [NC 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L331) · Units in the word series ring
- **NS** · [C566](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L128) · [NC 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L358) · Polynomial support
- **NS** · [C567–568](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L134) · [NC 3.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L417) · Rational closure
- **NS** · [C569](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L143) · [NC 3.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L446) · Recognizability
- **NS** · [C570–573](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/Schutzenberger.lean#L51) · [NC 3.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L486) · Schützenberger and the unrestricted forward direction
- **NS** · [C574–575](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L151) · [NC 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L539) · Proper systems
- **NS** · [C576–577](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L159) · [NC 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L566) · Characteristic series of languages
- **NS** · [C578](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/FreeGroupIdentitySeries.lean#L377) · [NC 4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L596) · Free group identity
- **NS** · [C579–580](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/Jacobian.lean#L119) · [NC 4.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L622) · Nonsingular Jacobian
- **NS** · [C581](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/Jacobian.lean#L361) · [NC 4.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L662) · Abelianization
- **NS** · [C582](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/Hadamard.lean#L446) · [NC 4.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L683) · Hadamard closure
- **NS** · [C583](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/Diagonal.lean#L244) · [NC 5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L755) · Noncommutative diagonal
- **NS** · [C584–585](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/LaurentPolynomialPowers.lean#L249) · [NC 5.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L774) · Constant terms of powers and rational diagonal representation
- **PT** · [C586](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/PlaneSTree.lean#L319) · [NC 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L117) · Finiteness of each size
- **M** · [C587](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Tree/Catalan.lean#L408) · [M](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Enumerative/Catalan/Basic.lean#L102) · Rewrite the shifted binomial form
- **HD** · [C588–589](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/Diagonal.lean#L107) · [HD 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L391) · Central binomial test
- **WX** · [C590](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/LatticePath/StepSetPath.lean#L35) · [NC 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L295) · Finite fibers for allowed steps
- **NS** · [C591](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/Schutzenberger.lean#L234) · [NC 3.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L486) · Infinite alphabet obstruction
- **NS** · [C592](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/ProperSystem.lean#L213) · [NC 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L566) · Constants
- **NS** · [C593](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/Diagonal.lean#L46) · [NC 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L734) · Laurent specialization
- **NS** · [C594](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/FreeGroupIdentitySeries.lean#L442) · [NC 4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L596) · Identity language
- **NS** · [C595–596](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/NoncommutativeSeries/Jacobian.lean#L312) · [NC 4.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L622) · Fraction field transport
- **HD** · [C597](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/Basic.lean#L87) · [HD 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L295) · Constant test
- **NS** · [C598](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/EvalOne.lean#L862) · [NC 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/NoncommutativeRationalAndAlgebraicSeries/README.md#L705) · Specialization witness
- **T** · [C599](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/DFinite.lean#L638) · [T](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/RingTheory/PowerSeries/DFinite/Basic.lean#L319) · Zero series
- **HD** · [C600](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/DFinite.lean#L643) · [HD 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L459) · Zero recurrence
- **HD** · [C601](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/AlgebraicSeries/DFiniteOfAlgebraic.lean#L870) · [HD 6.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/HadamardProductsAndDFiniteSeries/README.md#L671) · Identity substitution

### Symmetric functions and tableaux

- **TAI** · [C602](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L5886) · [TB 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L307) · Finite skew standard tableaux
- **SW** · [C603–604](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basic.lean#L233) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Grading and direct sum
- **T** · [C605](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/YoungDiagramOf.lean#L104) · [T](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Enumerative/Partition/Conjugate.lean#L169) · Transport conjugation to diagrams
- **T** · [C606](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/YoungDiagramOf.lean#L115) · [T](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Young/Partitions.lean#L48) · Compare containment row by row
- **T** · [C607](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/Dominance.lean#L178) · [T](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Enumerative/Partition/Conjugate.lean#L235) · Reverse dominance
- **SF** · [C608–609](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Partition/Dominance.lean#L186) · [SF 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L173) · Triangular ordering
- **SF** · [C610–614](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basis/Monomial.lean#L209) · [SF 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L116) · Monomial basis
- **SF** · [C615–619](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basis/Elementary.lean#L187) · [SF 1.2–1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L150) · Elementary generators and transition counts
- **SF** · [C620–622](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basis/Elementary.lean#L262) · [SF 1.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L322) · Infinite dual kernel
- **SF** · [C623–624](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basis/FundamentalTheorem.lean#L116) · [SF 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L173) · Binary margin triangularity
- **SW** · [C625–627](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basis/FundamentalTheorem.lean#L176) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Elementary basis and free generators
- **SF** · [C628–632](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basis/CompleteHomogeneous.lean#L76) · [SF 1.2–1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L150) · Complete functions and matrix counts
- **SF** · [C633–634](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basis/CompleteHomogeneous.lean#L250) · [SF 3.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L747) · All-ones evaluations
- **SF** · [C635–636](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Cauchy/Kernel.lean#L181) · [SF 1.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L322) · Infinite ordinary kernel
- **SW** · [C637–646](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Omega.lean#L165) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Involution and complete generators
- **SF** · [C647–649](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basis/PowerSum.lean#L96) · [SF 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L173) · Power sums and ordered blocks
- **SW** · [C650–652](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basis/PowerSum.lean#L225) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Rational power sum coordinates
- **M** · [C653–654](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/CycleTypeCard.lean#L124) · [M](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Centralizer.lean#L695) · Restore singletons in the partition and use orbit–stabilizer for centralizers
- **SW** · [C655](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/CycleTypeCard.lean#L177) · [SW 7.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L551) · Sign in cycle coordinates
- **SF** · [C656–659](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Cauchy/PowerSum.lean#L50) · [SF 1.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L322) · Exponential kernels
- **SW** · [C660–662](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Omega/PowerSum.lean#L290) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Involution and power sum expansions
- **SF** · [C663](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L182) · [SF 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L465) · Specialization
- **SF** · [C664–671](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/FiniteVariables/Restriction.lean#L40) · [SF 1.7](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L374) · Finite bases and involution
- **SF** · [C672–681](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Specialization/Principal.lean#L273) · [SF 3.2–3.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L637) · Finite and stable evaluations
- **SF** · [C682–687](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Specialization/Exponential.lean#L44) · [SF 3.4–3.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L704) · Exponential specializations
- **SW** · [C688–691](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/ScalarProduct.lean#L184) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Hall form
- **SF** · [C692](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/ScalarProduct.lean#L245) · [SF 1.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L242) · Dual bases
- **SW** · [C693–695](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/ScalarProduct.lean#L263) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Norms and involution
- **SF** · [C696–701](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L189) · [SF 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L348) · Skew coefficients and Kostka expansions
- **TAI** · [C702–705](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/StandardTableauCount.lean#L414) · [TB 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L307) · Chains, extensions and lattice words
- **TEN** · [C706](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Schur/Kostka.lean#L127) · [TB 5.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L774) · Reverse Kostka numbers
- **SF** · [C707–709](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Schur/Kostka.lean#L141) · [SF 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L173) · Kostka triangularity
- **SW** · [C710–711](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Schur/Kostka.lean#L193) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Schur basis
- **SW** · [C712–716](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/RowInsertion.lean#L953) · [SW 7.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L483) · Row insertion and biwords
- **T** · [C717–718](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/RSK.lean#L56) · [T](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Young/KnuthCorrespondence.lean#L361) · Convert matrices to sorted pairs and transport both contents
- **SW** · [C719–720](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/RSK.lean#L94) · [SW 7.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L483) · Permutation specialization
- **SF** · [C721](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/CauchyIdentity.lean#L364) · [SF 1.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L322) · Schur Cauchy kernel
- **SW** · [C722](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/CauchyIdentity.lean#L393) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Orthonormality
- **SF** · [C723–727](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/CauchyIdentity.lean#L419) · [SF 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L173) · Integral change of basis and matrix counts
- **T** · [C728](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/CauchyIdentity.lean#L525) · [T](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/RepresentationTheory/Symmetric/Specht/SumOfSquares.lean#L61) · Transport indexing by diagrams
- **TAI** · [C729–734](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/InversionPoset.lean#L814) · [TB 4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L639) · Inversion poset and growth
- **SW** · [C735](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/RSK/Symmetry.lean#L174) · [SW 7.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L483) · Transpose
- **TAI** · [C736–737](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/RSK/Symmetry.lean#L235) · [TB 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L582) · Symmetric matrices
- **SF** · [C738](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/SumSchurFun.lean#L584) · [SF 4.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L766) · Sum of Schur functions
- **TAI** · [C739–740](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/RSK/Symmetry.lean#L85) · [TB 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L582) · Involutions
- **TAI** · [C741–742](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/DualRSK.lean#L52) · [TB 4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L609) · Dual insertion
- **SF** · [C743–744](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/DualCauchyIdentity.lean#L224) · [SF 1.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L322) · Dual kernel
- **SW** · [C745](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/OmegaSchur.lean#L269) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Schur conjugation
- **SW** · [C746–754](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Bialternant/Alternant.lean#L134) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Finite alternants and bialternant comparison with ClassicalGroups 4.2
- **SF** · [C755](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Schur/SkewAdjoint.lean#L35) · [SF 2.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L582) · Pieri products
- **SF** · [C756–764](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Schur/SkewAdjoint.lean#L79) · [SF 2.1–2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L306) · Adjoints and skew coefficients
- **SF** · [C765–767](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/JacobiTrudi.lean#L124) · [SF 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L393) · Skew determinants
- **TEN** · [C768](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/BorderStrip.lean#L306) · [TB 5.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L799) · Border strips
- **SF** · [C769–770](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/MurnaghanNakayama.lean#L471) · [SF 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L471) · Rim-hook multiplication
- **TEN** · [C771–773](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/PowerSumExpansion.lean#L167) · [TB 5.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L799) · Skew character expansion
- **SW** · [C774–775](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/Orthogonality.lean#L215) · [SW 7.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L551) · Character orthogonality
- **TEN** · [C776–777](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/Staircase.lean#L184) · [TB 5.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L799) · Staircase and identity cycle type
- **SW** · [C778–784](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/CharacteristicMap.lean#L120) · [SW 7.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L730) · Characteristic and induction
- **SW** · [C785–788](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/IrreducibleCharacter.lean#L222) · [SW 7.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L730) · Virtual characters and multiplicities
- **SF** · [C789–795](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric.lean#L55) · [SF 5.1–5.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L1120) · Quasisymmetric bases and symmetric image
- **SF** · [C796](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/SkewSchurFundamental.lean#L67) · [SF 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L962) · Fundamental function of a single compatible word
- **LPt** · [C797](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/SkewSchurFundamental.lean#L92) · [SF 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L962) · Disjoint decomposition by linear extension
- **SF** · [C798](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/SkewSchurFundamental.lean#L104) · [SF 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L962) · Fundamental quasisymmetric expansion
- **SF** · [C799–801](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/SkewSchurFundamental.lean#L143) · [SF 5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L988) · Descent expansion
- **TEN** · [C802](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric/PrincipalSpecialization.lean#L282) · [TB 5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L722) · Skew descent sets
- **SF** · [C803–805](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric/PrincipalSpecialization.lean#L311) · [SF 5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L988) · Major specialization
- **PP** · [C806–808](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/GeneratingFunction.lean#L286) · [PP 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PlanePartitions/README.md#L279) · Trace and weight
- **PP** · [C809–810](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/GeneratingFunction.lean#L696) · [PP 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PlanePartitions/README.md#L335) · Symmetric plane partitions
- **SF** · [C811–816](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/HookContent.lean#L481) · [SF 3.2–3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L489) · Hook-content specialization
- **SF** · [C817](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/HookContent.lean#L935) · [SF 5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L988) · Major index formula
- **T** · [C818](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/HookContent.lean#L949) · [T](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Young/HookLength/Formula.lean#L312) · Use the characteristic-zero quotient form at the rationals
- **SF** · [C819](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/MacMahonBox.lean#L393) · [SF 3.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L720) · Box product on the carrier of PlanePartitions 1.3
- **PP** · [C820–821](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PlanePartition/ReversePlanePartition.lean#L336) · [PP 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/PlanePartitions/README.md#L471) · Weak and positive reverse fillings
- **TEN** · [C822–825](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric/RSKDescent.lean#L363) · [TB 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L688) · Recording and insertion descents
- **TEN** · [C826–831](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric/BorderStripSchur.lean#L750) · [TB 5.1–5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L688) · Ribbon and paired descent sets
- **TEN** · [C832–834](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/DoubleEulerian.lean#L386) · [TB 5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L748) · Double Eulerian identities
- **TAI** · [C835](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Schensted.lean#L465) · [TB 4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L639) · First-row entries via inversion layers and minimal final values
- **T** · [C836](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Schensted.lean#L480) · [T](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Young/LongestSubsequence.lean#L138) · Convert a permutation word to a tableau first row
- **SW** · [C837–838](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Schensted.lean#L577) · [SW 7.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L443) · Greene invariants and counts
- **TAI** · [C839–845](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/RowColumnInsertion.lean#L820) · [TB 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L209) · Column insertion, reversal and dual Greene
- **TEN** · [C846](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Schensted.lean#L829) · [TB 5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L688) · Joint shape and descent statistics
- **SF** · [C847](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L198) · [SF 4.8](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L1086) · Cycle indicators
- **M** · [C848](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/PolyaEnumeration.lean#L337) · [M](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Quotient.lean#L267) · Divide after casting into the rationals
- **SF** · [C849–850](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/PolyaEnumeration.lean#L279) · [SF 4.8](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L1086) · Pattern inventory
- **SW** · [C851](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Permutation/CycleTypeCard.lean#L145) · [SW 7.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L551) · Realizing cycle types
- **SF** · [C852](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Schur/Kostka.lean#L156) · [SF 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L173) · Linear extension of dominance
- **SW** · [C853](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/FiniteVariables/SchurPolyBasis.lean#L88) · [SW 7.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L679) · Scalar product
- **T** · [C854](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/ClassFunction.lean#L219) · [T](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/Young/StandardTableau/Reading.lean#L238) · Nonempty standard fillings
- **TAI** · [C855](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/PPartition/SkewSchurFundamental.lean#L231) · [TB 2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L307) · Skew existence
- **TEN** · [C856–858](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric/BorderStripSchur.lean#L264) · [TB 5.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L799) · Border-strip coordinates
- **SW** · [C859–860](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/ClassFunction.lean#L92) · [SW 7.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L730) · Virtual character closure

### Tableau algorithms and representations

- **TAI** · [C861–865](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L6466) · [TB 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L175) · Standardization keys
- **TAI** · [C866–867](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Knuth/GreeneInvariants.lean#L189) · [TB 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L209) · Shape and subsequence unions
- **TAI** · [C868–873](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L211) · [TB 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L111) · Knuth classes and reading words
- **TAI** · [C874–879](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Knuth/KnuthEquivalence.lean#L177) · [TB 1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L209) · Greene invariance
- **TAI** · [C880–890](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Knuth/KnuthEquivalence.lean#L139) · [TB 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L260) · Slides and rectification using SchurWeyl 7.1
- **TAI** · [C891–894](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/SlideSequence.lean#L274) · [TB 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L342) · Growth diagrams
- **TAI** · [C895–898](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Evacuation/PosetEvacuation.lean#L648) · [TB 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L382) · Evacuation and reflection using SchurWeyl 7.2
- **TEN** · [C899](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/JeuDeTaquinRule.lean#L216) · [TB 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L417) · Rectification form of Littlewood–Richardson
- **SW** · [C900](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/LRTableauCount.lean#L233) · [SW 7.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/SchurWeyl/README.md#L483) · Lattice word rule
- **TEN** · [C901–902](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/LRTableauCount.lean#L117) · [TB 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L417) · Standardization and restriction
- **TEN** · [C903–904](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/IntertwiningBijection.lean#L583) · [TB 3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L468) · Intertwining counts
- **TEN** · [C905](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/BZPattern.lean#L1413) · [TB 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L516) · Berenstein–Zelevinsky patterns

### Characters, plethysm and auxiliary results

- **CG** · [C906–910](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/Character/WeightMultiset.lean#L416) · [CG 3.1–4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L313) · Weights and Laurent character
- **CG** · [C911](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/Character/WeightMultiset.lean#L520) · [CG 4.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L936) · Eigenvalue evaluation
- **CG** · [C912](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/Character/TorusWeightSpace.lean#L152) · [CG 4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L823) · Direct sums
- **CG** · [C913–915](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/RationalCompleteReducibility.lean#L353) · [CG 3.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L421) · Reducibility and homogeneous pieces
- **CG** · [C916–918](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/Character/HomogeneousComponent.lean#L238) · [CG 3.3–4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L357) · Classification and determinant twists
- **CG** · [C919](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/Multiplicity.lean#L431) · [CG 4.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L912) · Multiplicities
- **CG** · [C920–921](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/Dimension.lean#L53) · [CG 4.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L936) · Dimension at the identity
- **CG** · [C922–926](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/SpecialLinear/RestrictSL.lean#L127) · [CG 3.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L375) · Restriction to the special linear group
- **CG** · [C927–928](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/SpecialLinear/XiSchurBasis.lean#L327) · [CG 4.7](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L956) · Character basis
- **CG** · [C929–930](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/TensorProductCharacter.lean#L150) · [CG 4.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L756) · Tensor products
- **CG** · [C931](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/Composition.lean#L250) · [CG 4.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L873) · Composition
- **SF** · [C932–937](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L278) · [SF 4.3–4.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L669) · Plethystic rules
- **CG** · [C938](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/CompositionPlethysm.lean#L226) · [CG 4.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L873) · Plethystic character
- **SF** · [C939](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Plethysm/SchurPositivity.lean#L194) · [SF 6.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L1461) · Schur positivity
- **SF** · [C940–941](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/WreathNormalizer.lean#L231) · [SF 6.1–6.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L1332) · Wreath embedding and characteristic
- **TAI** · [C942–943](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L226) · [TB 2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L260) · Corner and slide relations
- **TAI** · [C944](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L242) · [TB 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L382) · Evacuation operator
- **TAI** · [C945](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L253) · [TB 1.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L175) · Standardization
- **TEN** · [C946](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Characterizations.lean#L264) · [TB 3.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L516) · Pattern predicate
- **TAI** · [C947–949](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Knuth/KnuthEquivalence.lean#L64) · [TB 1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L111) · Reading and Knuth moves
- **TAI** · [C950](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/DiagramChain.lean#L110) · [TB 2.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L342) · Slide sequences
- **TAI** · [C951](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/Evacuation/DeltaOperator.lean#L267) · [TB 2.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L382) · Evacuation entries
- **TEN** · [C952](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/Standardization.lean#L222) · [TB 3.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/TableauCombinatorics/README.md#L417) · Restriction and reading
- **CG** · [C953–954](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/GLRepresentation/RationalRepBasis.lean#L276) · [CG 0.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L158) · Basis criteria
- **SF** · [C955](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricGroupCharacter/WreathNormalizer.lean#L245) · [SF 6.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/SymmetricFunctions/README.md#L1375) · Rationality of wreath character
- **SF** · [C956](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Plethysm/NegPsumOne.lean#L77) · [SF 4.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/7cf6c13cf0d8e939fb5261c5a546db70c459368d/TauCetiRoadmap/SymmetricFunctions/README.md#L669) · Negation and involution
- **CG** · [C957](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Plethysm/SumSchurFun.lean#L276) · [CG 4.8](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abb8bafab39c4b7aa9a03efb2ef4d5df04db1d14/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md#L983) · Model representation
