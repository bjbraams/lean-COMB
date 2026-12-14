# Roadmap plans: enumerative combinatorics and formal series

This file plans a family of Tau Ceti roadmaps for the principal results of [GAPS.md](GAPS.md):
the enumerative combinatorics, finite sums and formal series that neither Mathlib nor Tau Ceti
proves. The roadmaps follow the rules of the Tau Ceti roadmap repository
([CONTRIBUTING](https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/CONTRIBUTING.md) and the
README checklist "Writing a roadmap"):
- every milestone rests on Mathlib, Tau Ceti, earlier material in the same roadmap, or a cited
  roadmap;
- nothing is optional, deferred or "for later";
- conventions are pinned;
- the README is definitive, and `Suggested.lean` gives suggested forms.

The mathematical source of every target is the numbered statement of [SYNOPSIS.md](SYNOPSIS.md)
cited by its number; [STRUCTURE.md](STRUCTURE.md) records what the pinned libraries prove. Every
selected statement of GAPS.md is formalized and proved in the Lean library of this project,
published at [github.com/bjbraams/lean-COMB](https://github.com/bjbraams/lean-COMB);
[COVERAGE.md](COVERAGE.md) maps each statement to its declarations. Each roadmap cites that
library in its section "Prior formalization", by commit and module path, as a source and not as
the specification.

The family consumes what the roadmaps of the Tau Ceti roadmap repository own, on main or in an
open pull request, and keeps as targets only material that no other roadmap owns. An open roadmap
owns what it states; the drafts of this family are not filed and yield to it.

## 1. Position in the Tau Ceti landscape

The roadmaps that own material of GAPS.md, or border it, are listed here with what they own.
Each roadmap of the family records, in its supplier contracts, the precise sections it consumes.

Roadmaps on main that own selected statements outright, so that the family states them at most as
prose corollaries or Checks:
- [ClassicalArithmeticCompletion](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/ClassicalArithmeticCompletion):
  the Gregory–Newton expansion in `K[X]` (3.38: GAPS 5.4), Pólya's theorem on `Int(ℤ)` (3.43: GAPS
  5.6), Jacobi's triple product in formal power series (4.40: GAPS 10.4), the Euler (zigzag)
  numbers, André's theorem, `sec + tan` and the tangent–Bernoulli formula (2.4, 2.29, 2.30, 2.49:
  GAPS 14.6), rational generating functions, linear recurrences and closed forms over `ℂ` (2.59:
  GAPS 4.2 over `ℂ`), Eulerian numbers and Worpitzky's identity (2.18, 2.39: part of GAPS 7.9).
- [SpecialFunctionsHypergeometric](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/SpecialFunctionsHypergeometric)
  4.2: Gauss's sum and the Chu–Vandermonde identity (GAPS 6.1).
- [SpecialFunctionsGeneralizedHypergeometric](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/SpecialFunctionsGeneralizedHypergeometric)
  4.3: the Pfaff–Saalschütz sum (GAPS 6.2); 4.4–4.5 use WZ pairs and Zeilberger's method as proof
  methods for named sums.
- [QSeriesPartitionsAndMockModularForms](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/QSeriesPartitionsAndMockModularForms):
  q-Pochhammer products (1.2–1.6), the q-binomial theorem and Euler's identities (2.4: GAPS 10.6),
  rectangle partitions and Gaussian coefficients (3.1), Rogers–Ramanujan with both counting forms
  (3.3: GAPS 10.7), the partition series (3.5), the Durfee-square series of the rank generating
  function (4.3: GAPS 10.9, Durfee identity).
- [ArithmeticStatisticsPartIV](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/ArithmeticStatisticsPartIV)
  3.2: Gaussian coefficients, their Pascal rule and Cauchy's q-binomial theorem (GAPS 10.5 with
  QSeries 3.1).
- [BienaymeGaltonWatsonTrees](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/BienaymeGaltonWatsonTrees):
  plane trees (1.1), forest codes (2.1), the cycle lemma for entries at most `1` (2.4: GAPS 3.5 in
  that form), Vervaat's rotation (2.5), the Catalan count of plane trees and the count by type
  (2.6: GAPS 15.2 for plane trees, 15.5 for degree sequences), partition functions of weighted
  plane trees (4.1).
- [SpanningTreesAndShortestPaths](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/SpanningTreesAndShortestPaths)
  5.1–5.2: the Prüfer correspondence, Cayley's formula and the degree-prescribed count (GAPS 15.6).
- [RandomWalkFluctuationTheory](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/RandomWalkFluctuationTheory)
  1.3: the ballot theorem (GAPS 15.3, ballot part).
- [RungeKuttaOrderTheoryAndBSeries](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/RungeKuttaOrderTheoryAndBSeries)
  2.3: Pólya's equation for rooted trees in product form (GAPS 15.7, product form).
- [SpecialFunctionsGamma](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/SpecialFunctionsGamma)
  4.3: `Complex.lah` by its closed form and the two Lah expansions over `ℂ` (GAPS 9.1, 9.2 in part).
- [SpecialFunctionsOrthogonalPolynomialsGeneral](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/SpecialFunctionsOrthogonalPolynomialsGeneral)
  10.3: `derivativeAction`, `IsSheffer` and `isSheffer_iff`, the Bernoulli and Hermite cases (GAPS
  11.2, 11.6, 11.7 in part).
- [AsymptoticExpansions](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/AsymptoticExpansions)
  13.6: Darboux's method, which with the principal parts gives GAPS 16.2; Layer 5: Laplace's
  method and saddle points.
- [ExplicitZetaBounds](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/ExplicitZetaBounds)
  1.1–1.2: Stirling's series for `log Γ` with remainder and its enveloping property (GAPS 16.5 at
  `z = n`).
- [ModularForms](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/ModularForms)
  0.2: the transformation of the Dedekind eta function, which PartitionFunctionAsymptotics names
  beside Mathlib's `ModularForm.eta_comp_eq_csqrt_I_inv`.

Open pull requests of the roadmap repository that own or border material of the family:
- AnalyticCombinatoricsSingularityAnalysis (#3472, by the author of this family): Δ-domains,
  the standard scale, the transfer theorems, Pringsheim's theorem and tree functions (GAPS 16.1,
  16.3, 16.4).
- ExponentialFormulaAndLabelledStructures (#3561): the exponential formula in block-weight form
  (1.1–1.2: GAPS 4.5), set partitions counted by `Nat.stirlingSecond` (2.1), the generating
  functions of Stirling numbers of the second kind and Bell numbers (2.2), permutations by cycle
  lengths (2.3), with the derangement generating function as a Check.
- MobiusFunctionsOfLattices (#3906): Möbius functions of lattices, the Boolean lattice, and the
  partition lattice (4.1: GAPS 4.4 in part).
- TransferMatrixMethod (#3904): rational generating functions of transfer matrices and of freely
  generated submonoids of words; borders GAPS 4.2 and 4.7.
- RiffleShufflesAndFiniteFieldPolynomials (#3453): Lyndon words and their multisets; borders the
  necklace count of GAPS 4.7.

GAPS 16.2 and 16.5 are prose corollaries of AsymptoticExpansions 13.6 and ExplicitZetaBounds
1.1–1.2, and the family names them in Scope without restating them.

## 2. The family

The family consists of nine roadmaps. Each has its own directory `Roadmaps/<Name>/` with the files
`README.md` (the roadmap), `Suggested.lean` (suggested signatures, compiled with `sorry`),
`metadata.toml` (the arXiv topic) and `notes.md` (working notes that are not part of the roadmap:
the map from GAPS entries to targets, decisions, numerical checks) with its scripts in `notes/`.

Each roadmap is listed with its topic, its size (layers, and theorems stated with `sorry` in
`Suggested.lean`), the selected statements of GAPS.md it owns (in full, or for the part named),
and the selected statements of its sections that other roadmaps own:
- **FormalLagrangeInversion** (`math.CO`): formal powers, formal differential equations, the
  formal inverse and implicit function theorems, and Lagrange inversion in all its forms.
  - Size: 7 layers, 64 theorems.
  - Owned: 1.7; 1.8; 1.9; 1.10; 3.1; 3.2; 3.3; 3.4; 3.5 (the cycle lemma for integer entries with
    sum `1`; its weighted form is a prose corollary of BienaymeGaltonWatsonTrees 2.6); 15.4 (the
    Fuss–Catalan series and its powers); 15.5 (the expansion of `f = xφ(f)` over plane trees); 15.6
    (the tree function `T = x e^T` and the forest counts).
  - External: the cycle lemma for entries at most `1`, the plane-tree counts and the count by type
    (BienaymeGaltonWatsonTrees 2.4, 2.6); Cayley's formula (SpanningTreesAndShortestPaths 5.2);
    analytic tree functions (AnalyticCombinatoricsSingularityAnalysis 5.2).
- **HadamardProductsAndDFiniteSeries** (`math.CO`): Hadamard products and diagonals of rational
  and algebraic series, and the closure of D-finite series.
  - Size: 6 layers, 50 theorems.
  - Owned: 2.5; 2.6.
  - External: the rationality predicate of ClassicalArithmeticCompletion 2.26; Tau Ceti's
    `PowerSeries.IsDFinite` with its ring operations (the P-recursive equivalence is not at the
    submission pin and is owned here, 5.1); `dfiniteOrder` of DiophantineApproximationAndTranscendence 5.1.
- **SymbolicMethodAndCombinatorialClasses** (`math.CO`): combinatorial classes, the labelled and
  unlabelled constructions, inversion formulas, and the tree and Catalan families they count.
  - Size: 6 layers, 32 theorems.
  - Owned: 4.2 (over an arbitrary field, and the polynomial case); 4.3; 4.4 (Möbius inversion with
    finite principal ideals, without a bottom element; the divisor case is a corollary of Mathlib's
    `moebius_inversion_bot`); 4.5 (the compositional form, as a prose corollary); 4.6; 4.7 (with the
    necklace count by Burnside's lemma); 15.2 (triangulations, 231-avoiding permutations, standard
    Young tableaux of shape `(n, n)`); 15.3 (Narayana numbers by peaks of Dyck paths); 15.7 (Pólya's
    equation in exponential form, and Otter's formula).
  - External: 4.2 over `ℂ` (ClassicalArithmeticCompletion 2.59); the exponential formula
    (ExponentialFormulaAndLabelledStructures 1.1–1.2); the Möbius function of the partition and
    Boolean lattices (MobiusFunctionsOfLattices); plane trees and the ballot theorem
    (BienaymeGaltonWatsonTrees 2.6, RandomWalkFluctuationTheory 1.3); Pólya's equation in product
    form (RungeKuttaOrderTheoryAndBSeries 2.3).
- **StirlingLahAndBellNumbers** (`math.CO`): Stirling numbers of both kinds, Lah numbers, Bell
  numbers and Eulerian numbers, with their combinatorial meanings, expansions, orthogonality,
  generating functions and congruences.
  - Size: 6 layers, 49 theorems.
  - Owned: 7.1 (the first kind); 7.2; 7.3; 7.4; 7.5 (the first kind, and the ordinary generating
    function of the second kind); 7.9 (the relation `m! S(n,m) = Σ_k ⟨n k⟩ C(k, n−m)`); 8.1
    (Dobiński's formula); 8.7; 9.1 (ordered set partitions and the recurrence over `ℕ`); 9.2 (the
    inverse matrices and `L = c ⋅ S`).
  - External: set partitions by `Nat.stirlingSecond`, the exponential and bivariate generating
    functions of 7.5 and the Bell generating function of 8.1
    (ExponentialFormulaAndLabelledStructures 1.1, 2.1–2.2); Eulerian numbers, Worpitzky's identity
    and, as a prose corollary of 2.39(d), the series `Σ m^d x^m` (ClassicalArithmeticCompletion
    2.18, 2.39); `Complex.lah` and the Lah expansions over `ℂ`
    (SpecialFunctionsGamma 4.3).
- **BellPolynomialsAndRiordanArrays** (`math.CO`): partial and complete Bell polynomials, formal
  Faà di Bruno, moments and cumulants, and the ordinary and exponential Riordan groups.
  - Size: 6 layers, 67 theorems.
  - Owned: 8.3; 8.5; 8.6 (the inverse formula for cumulants); 12.1; 12.2; 12.3; 12.5 (exponential
    Riordan arrays, the Bell matrix and the Pascal, Stirling and Lah arrays). The special values
    of 8.4 (not selected) are prose targets. Powers, Faà di Bruno and the Bell matrices hold over
    every commutative ring.
  - External: the exponential formula in block-weight form
    (ExponentialFormulaAndLabelledStructures 1.1–1.2); the partition-lattice Möbius function
    (MobiusFunctionsOfLattices 4.1).
- **FiniteOperatorCalculus** (`math.CO`): shift-invariant operators, delta operators, sequences of
  binomial type, Sheffer and Appell sequences, umbral composition and connection constants.
  - Size: 6 layers, 53 theorems.
  - Owned: 11.1; 11.2 (delta operators for general `f′(0)`, and the named pairs); 11.3; 11.4;
    11.5; 11.6 (the Sheffer identity and `sₙ = S⁻¹pₙ`); 11.7 (the binomial form and the Appell
    group); 11.8; 11.9; 11.11; 12.5 (the correspondence with the exponential Riordan group).
  - External: `derivativeAction`, `IsSheffer` and `isSheffer_iff` with the Bernoulli and Hermite
    cases (SpecialFunctionsOrthogonalPolynomialsGeneral 10.3); the expansions of `(x)ₙ` and
    `x⁽ⁿ⁾` that serve as connection-constant instances (StirlingLahAndBellNumbers 1.2,
    SpecialFunctionsGamma 4.3). The Sheffer sequences are the row polynomials of exponential
    Riordan arrays (generating function `g e^{xφ}`); the README translates this to Roman's pairs.
- **HypergeometricTermsAndCreativeTelescoping** (`math.CO`): hypergeometric and proper
  hypergeometric terms, Gosper's algorithm, Zeilberger's creative telescoping and
  Wilf–Zeilberger pairs.
  - Size: 6 layers, 50 theorems.
  - Owned: 6.3; 6.4; 6.5. Hypergeometric terms are defined over fields of characteristic `0`,
    where the polynomial relations at the natural numbers are not vacuous; Gosper–Petkovšek forms
    and WZ pairs are stated over any field.
  - External: the named sums that serve as Checks (SpecialFunctionsHypergeometric 4.2,
    SpecialFunctionsGeneralizedHypergeometric 4.3–4.5).
- **EulerAndNorlundPolynomials** (`math.NT`): Euler polynomials, their relation to Bernoulli
  polynomials, Dirichlet beta values, the Bernoulli–Stirling formula and higher-order Bernoulli
  polynomials.
  - Size: 7 layers, 56 theorems.
  - Owned: 13.6; 13.7; 14.1 (the Euler polynomials); 14.2; 14.4; 14.7; and, not selected, 14.3 and
    14.5.
  - External: the Euler numbers, André's theorem and the tangent numbers
    (ClassicalArithmeticCompletion 2.4, 2.29, 2.30); the generating function of the Stirling
    numbers of the second kind (ExponentialFormulaAndLabelledStructures 2.2); real powers of power
    series (FormalLagrangeInversion 1.1).
- **PartitionFunctionAsymptotics** (`math.NT`): the divisor-sum recurrence, self-conjugate
  partitions, and the Hardy–Ramanujan asymptotic formula.
  - Size: 5 layers, 38 theorems.
  - Owned: 10.8; 10.9 (self-conjugate partitions and partitions into distinct odd parts); 16.6.
  - External: the partition series and the Durfee-square series
    (QSeriesPartitionsAndMockModularForms 3.5, 4.3); Euler's pentagonal identity (Mathlib's
    `eulerFunction`); the eta transformation (ModularForms 0.2), named as a border.

A roadmap also owns, as basic theory, the definitions and lemmas its targets need and that no
other roadmap owns: a selected statement is a milestone inside a fuller development, not the
whole of it (README checklist, "Build the library").

### 2.1 Ownership of shared objects

Inside the family each shared object has one owner:
- **FormalLagrangeInversion** owns the formal powers `f^a` of principal units over `ℚ`-algebras,
  the solution operator of `f = x φ(f)`, the compositional inverse beyond Mathlib's unit case, and
  the residue forms of inversion. BellPolynomialsAndRiordanArrays (the Lagrange subgroup and the
  A-sequence), FiniteOperatorCalculus (inverse series `f̄`) and EulerAndNorlundPolynomials (the
  powers `F^a`, a verbatim copy of `powOf`) consume it.
- **StirlingLahAndBellNumbers** owns the signed Stirling numbers of the first kind, the `ℕ`-valued
  Lah numbers with their bridge to `Complex.lah`, the ordered set partitions, and Dobiński's
  formula. BellPolynomialsAndRiordanArrays (the Stirling and Lah arrays), FiniteOperatorCalculus
  (connection constants) and EulerAndNorlundPolynomials (Checks) consume them.
- **BellPolynomialsAndRiordanArrays** owns `riordanArray`, `expRiordanArray`, the Riordan groups,
  and the partial and complete Bell polynomials. FiniteOperatorCalculus consumes the exponential
  Riordan group.
- **FiniteOperatorCalculus** owns shift-invariant and delta operators, basic sequences, binomial
  type, umbral composition and the Pincherle derivative.
- **SymbolicMethodAndCombinatorialClasses** owns combinatorial classes, labelled and unlabelled,
  with their generating functions and constructions.
- **HypergeometricTermsAndCreativeTelescoping**, **HadamardProductsAndDFiniteSeries**,
  **EulerAndNorlundPolynomials** and **PartitionFunctionAsymptotics** own their own vocabulary and
  share none of it inside the family.

## 3. Parallelism and order of submission

The dependencies inside the family are:
- BellPolynomialsAndRiordanArrays uses FormalLagrangeInversion (the inverse series and the
  Lagrange subgroup) and StirlingLahAndBellNumbers (the Stirling and Lah arrays).
- EulerAndNorlundPolynomials uses FormalLagrangeInversion (the powers `powOf`).
- FiniteOperatorCalculus uses FormalLagrangeInversion, StirlingLahAndBellNumbers and
  BellPolynomialsAndRiordanArrays, and names EulerAndNorlundPolynomials in prose.
- The other five roadmaps use no roadmap of the family.

The roadmaps can therefore be submitted in three waves, and within a wave in parallel:
- **Wave 1:** FormalLagrangeInversion, HadamardProductsAndDFiniteSeries,
  SymbolicMethodAndCombinatorialClasses, StirlingLahAndBellNumbers,
  HypergeometricTermsAndCreativeTelescoping, PartitionFunctionAsymptotics.
- **Wave 2:** BellPolynomialsAndRiordanArrays, EulerAndNorlundPolynomials.
- **Wave 3:** FiniteOperatorCalculus.

When filed, each roadmap lists in its depends-on block the open pull requests it consumes (the
roadmaps on main it consumes are linked in its README):
- FormalLagrangeInversion: none.
- HadamardProductsAndDFiniteSeries: none.
- SymbolicMethodAndCombinatorialClasses: #3561.
- StirlingLahAndBellNumbers: #3561.
- BellPolynomialsAndRiordanArrays: #3561, #3906.
- FiniteOperatorCalculus: none outside the family.
- HypergeometricTermsAndCreativeTelescoping: none.
- EulerAndNorlundPolynomials: #3561.
- PartitionFunctionAsymptotics: none.

## 4. Conventions for the whole family

- **Formal series.** Mathlib's `PowerSeries R` (`R⟦X⟧`), `MvPowerSeries σ R`, `PowerSeries.subst`,
  `PowerSeries.exp`, `PowerSeries.derivative` and `LaurentSeries R`. Formal identities are stated
  over the most general coefficient ring the proof allows: a commutative ring, or a commutative
  `ℚ`-algebra when denominators `n!` occur; fields of characteristic `0` only where an inverse or
  a dimension argument needs them.
- **Exponential generating functions.** The exponential generating function of `a : ℕ → R` over a
  `ℚ`-algebra is `PowerSeries.mk fun n ↦ algebraMap ℚ R (n.factorial)⁻¹ * a n`. Where
  ExponentialFormulaAndLabelledStructures' `egf` is consumed it is a verbatim local copy.
- **Combinatorial numbers.** Stirling numbers are Mathlib's `Nat.stirlingFirst` (unsigned,
  counting permutations by cycles) and `Nat.stirlingSecond`; the signed numbers are
  `(-1) ^ (n - k) * Nat.stirlingFirst n k` in `ℤ`. Bell numbers are Mathlib's `Nat.bell`,
  Catalan numbers `catalan`, Bernoulli numbers `bernoulli` (with `B₁ = -1/2`) and
  `Polynomial.bernoulli`, Euler numbers ClassicalArithmeticCompletion's signed `eulerNumber`.
- **Partitions.** Mathlib's `Nat.Partition` and `Finpartition`.
- **External definitions.** A definition owned by another roadmap that a target needs is a
  verbatim local copy in `Suggested.lean`, in a section labelled with its owner and section. Open
  pull requests are named in prose with their section numbers, never linked and never set as code
  spans; roadmaps on main are linked.

## 5. Lean conventions for `Suggested.lean`

- Each file opens with the module header `module`, `public import`, then `@[expose] public
  section` and `noncomputable section`. Its module docstring opens with the standard note that
  `README.md` is the roadmap and the file suggests forms only.
- Imports are individual Mathlib and Tau Ceti modules (not `import Mathlib`). A file never imports
  another roadmap's `Suggested.lean` or the `COMB` library.
- Declarations live in the namespace `COMB`, with Mathlib-style namespaces inside it. When a
  roadmap is filed, `COMB` becomes `TauCetiRoadmap.<Name>` in `Suggested.lean`.
- `sorry` is honest: definitions have real bodies whenever the Mathlib vocabulary allows; a
  condition that cannot yet be stated is omitted, never replaced by a `Prop` field; stand-ins for
  declarations owned by another roadmap are labelled with that roadmap and section.
- The files form the non-default library `COMBRoadmaps` of this project (`lakefile.toml`). A draft
  is compiled with
  `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false Roadmaps/<Name>/Suggested.lean`,
  and only `sorry` warnings are acceptable.

## 6. Source baseline

The plan rests on [STRUCTURE.md](STRUCTURE.md), whose baseline is the project pin: Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (2026-11-16) and Tau Ceti
`d91980bdc255e6e50506be147ad9bcb88eb9fcc0` (2026-11-19). The roadmap repository was consulted at
`main` `2dcbb5be9` (2026-12-06), together with the heads of its 393 open pull requests, and the
latest Tau Ceti at `6231a9d8` (2026-12-06). A Tau Ceti result is cited as a supplier only if it
exists at the pin; results that exist only in later Tau Ceti revisions are named in the pull request
descriptions, not in the READMEs. The prior formalization is
[lean-COMB](https://github.com/bjbraams/lean-COMB) at commit `8341dcc`. Tau Ceti and the roadmap
repository change quickly, so each roadmap is rechecked against their current main before it is
filed. Two Tau Ceti results cited by EulerAndNorlundPolynomials,
`ZMod.hasSum_mul_zpow_neg_bernoulli` and
`DirichletCharacter.gaussSum_mul_tsum_inv_pow_eq_generalizedBernoulli`, exist at the pin but have no
build in the shared cache; they are named in prose and are to be imported and checked when that
roadmap is filed. The Mathlib pull requests on umbral and delta operators (#39410, #39465, #39498)
were closed without merging; they are cited as prior art.

Wave 1 was retargeted on 2026-12-06 to the submission pins of the roadmap repository, Mathlib
`1b1ccf4` and Tau Ceti `2fd255d`; waves 2 and 3 are to be retargeted the same way.

## 7. Decisions

Settled inside the family:
- Good's formula is stated with unit constant terms; the Laurent and residue forms of Lagrange
  inversion are kept over a commutative ring.
- 14.3 and 14.5 stay in EulerAndNorlundPolynomials as library API; lean-DLMF is cited at commit
  `0d91fdb`.
- Gosper's decision theorem rests on the degree bound; Zeilberger's algorithm and Hyper are
  under Beyond.
- Faà di Bruno keeps a Lean name in BellPolynomialsAndRiordanArrays, stated over every
  commutative ring; the 8.4 special values are prose there.
- FiniteOperatorCalculus credits SpecialFunctionsOrthogonalPolynomialsGeneral 10.3 for the
  normalized delta operators and states binomial type over a `ℚ`-algebra with `p₀ = 1` and a unit
  linear coefficient.
- A roadmap of the family is named by other members only once it is filed; before that it is
  described by content.

Settled with the owner of the family, as the drafts stand:
- SymbolicMethodAndCombinatorialClasses 2.1 keeps the rational-generating-function theorem over
  every field; it contains ClassicalArithmeticCompletion 2.59 as the case `ℂ`.
- HadamardProductsAndDFiniteSeries owns `IsPRecursive`.
- PartitionFunctionAsymptotics keeps its Layer 1, and StirlingLahAndBellNumbers its Lah API; each
  is to be rechecked against post-pin Tau Ceti (`durfeeSize`, the Lah numbers) when the pin moves.

To report upstream:
- ClassicalArithmeticCompletion on main: two locators to report to its owner (Stanley EC1
  Proposition 1.4.4 is on p. 33, cited as p. 40; Theorem 4.1.1 on p. 464, cited as p. 535).

## 8. Filed pull requests

Wave 1 (2026-12-06): FormalLagrangeInversion #4333, HadamardProductsAndDFiniteSeries #4334,
SymbolicMethodAndCombinatorialClasses #4335, StirlingLahAndBellNumbers #4336,
HypergeometricTermsAndCreativeTelescoping #4337, PartitionFunctionAsymptotics #4338.

Wave 2 (2026-12-06): BellPolynomialsAndRiordanArrays #4358, EulerAndNorlundPolynomials #4359.

Wave 3 (2026-12-06): FiniteOperatorCalculus #4385.
