# Combinatorial enumeration and formal series: coverage by the COMB library

This file is a companion to [GAPS.md](GAPS.md), [STRUCTURE.md](STRUCTURE.md) and
[SYNOPSIS.md](SYNOPSIS.md). For each of the 76 selected gaps of [GAPS.md](GAPS.md) it records
where the Lean library in [COMB](COMB), with root module [COMB.lean](COMB.lean), states and proves
the assertion, at the scope delimited by the assessment of the entry. All declarations live in
the namespace `COMB`.

Every selected gap is stated and proved in COMB. The library contains no admitted statements,
and its results depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

The library builds against Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
(16 November 2026) and TauCeti at `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`
(19 November 2026), the revisions used in [GAPS.md](GAPS.md) and [STRUCTURE.md](STRUCTURE.md),
with the Lean toolchain `leanprover/lean4:v4.36.0`.

Numbers $x.y$ are synopsis numbers, as in [GAPS.md](GAPS.md). Each entry names the principal
declarations with their full names and links the files that contain them; supporting lemmas are
not listed. A **Form** note records where the Lean statement differs in form from the statement
in [GAPS.md](GAPS.md), for instance by clearing denominators or by a shift of index. A
**Hypotheses** note records where the Lean statement needs fewer hypotheses than the statement in
[GAPS.md](GAPS.md).

## 1. Formal power series

Statements: [GAPS.md](GAPS.md#1-formal-power-series).

* **1.7. Powers and roots.** The power $f^a=\exp(a\log f)$ of a series with constant term $1$
  over a commutative $\mathbb Q$-algebra is `COMB.PowerSeries.powOf`, in
  [Powers.lean](COMB/FormalSeries/Powers.lean). The rules of exponents are
  `COMB.PowerSeries.powOf_add` and `COMB.PowerSeries.powOf_powOf`; the coefficients
  $a(a-1)\cdots(a-n+1)/n!$ of $(1+x)^a$ are `COMB.PowerSeries.coeff_powOf_one_add_X`, and over a
  binomial ring `COMB.PowerSeries.powOf_one_add_X_eq_binomialSeries` identifies $(1+x)^a$ with
  Mathlib's binomial series. Existence and uniqueness of $m$-th roots in $1+xK[[x]]$ is
  `COMB.PowerSeries.existsUnique_pow_eq`. Form: over a general $\mathbb Q$-algebra the binomial
  coefficients are written as falling factorials divided by $n!$.

* **1.8. Formal differential equations.** In
  [DifferentialEquation.lean](COMB/FormalSeries/DifferentialEquation.lean), with the
  antiderivative `COMB.PowerSeries.integral`: `COMB.PowerSeries.derivative_eq_mul_iff`
  characterizes the solutions of $Dy=ay$, $y(0)=c$ as $y=c\exp(\int a)$, and
  `COMB.PowerSeries.existsUnique_derivative_eq_mul` states existence and uniqueness. The equation
  $Dy=F(x,y)$ with $y(0)=0$ is `COMB.PowerSeries.existsUnique_derivative_eq_subst`.

* **1.9. Several variables.** The formal inverse function theorem, in both directions, is
  `COMB.MvPowerSeries.exists_subst_inverse_iff` in
  [InverseFunction.lean](COMB/FormalSeries/InverseFunction.lean), for finitely many variables
  over a commutative ring, with the Jacobian matrix at $0$ given by
  `COMB.MvPowerSeries.jacobianAtZero`.

* **1.10. Implicit function theorem.** `COMB.PowerSeries.existsUnique_subst_eq_zero` in
  [ImplicitFunction.lean](COMB/FormalSeries/ImplicitFunction.lean), for arbitrary
  $a\in K[[x,y]]$ over a commutative ring.

## 2. Formal Laurent series, residues, and algebraic and D-finite series

Statements:
[GAPS.md](GAPS.md#2-formal-laurent-series-residues-and-algebraic-and-d-finite-series).

* **2.5. Algebraic series.** Rational series are defined by `COMB.PowerSeries.IsRational` and
  Hadamard products by `COMB.PowerSeries.hadamard`
  ([Rational.lean](COMB/DFinite/Rational.lean), [Hadamard.lean](COMB/DFinite/Hadamard.lean)).
  Closure of rational series under Hadamard products is `COMB.PowerSeries.IsRational.hadamard`;
  the Hadamard product of a rational and an algebraic series in characteristic $0$ is
  `COMB.PowerSeries.IsRational.isAlgebraic_hadamard` in
  [RationalHadamard.lean](COMB/DFinite/RationalHadamard.lean); the algebraicity of the diagonal
  `COMB.MvPowerSeries.diagonal` of a rational series in two variables is
  `COMB.MvPowerSeries.IsRational.isAlgebraic_diagonal`, proved in
  [Diagonal.lean](COMB/DFinite/Diagonal.lean) over any field. The inclusion of rational series
  in the algebraic ones is `COMB.PowerSeries.IsRational.isAlgebraic`.

* **2.6. D-finite series and P-recursive sequences.** In
  [Closure.lean](COMB/DFinite/Closure.lean), closure of D-finite series under Hadamard products
  is `COMB.PowerSeries.IsDFinite.hadamard`, and closure under substitution of an algebraic
  series with zero constant term is `COMB.PowerSeries.IsDFinite.subst`. That algebraic series
  are D-finite is `COMB.PowerSeries.isDFinite_of_isAlgebraic` in
  [Algebraic.lean](COMB/DFinite/Algebraic.lean). Hypotheses: the closure under Hadamard products
  holds over any field.

## 3. Lagrange inversion

Statements: [GAPS.md](GAPS.md#3-lagrange-inversion).

* **3.1. Lagrange inversion formula.** The solution of $f=x\varphi(f)$ is
  `COMB.PowerSeries.lagrangeSolution`, with existence `COMB.PowerSeries.lagrangeSolution_eq` and
  uniqueness `COMB.PowerSeries.eq_lagrangeSolution`, for arbitrary $\varphi$ over a commutative
  ring ([Existence.lean](COMB/LagrangeInversion/Existence.lean)). The formula over a
  $\mathbb Q$-algebra without a unit hypothesis is
  `COMB.PowerSeries.coeff_subst_of_eq_X_mul_subst`, with the case of powers
  `COMB.PowerSeries.coeff_pow_of_eq_X_mul_subst`
  ([General.lean](COMB/LagrangeInversion/General.lean)). When $\varphi(0)$ is a unit, the
  formula for every integer power is `COMB.PowerSeries.coeff_zpow_of_eq_X_mul_subst`
  ([Laurent.lean](COMB/LagrangeInversion/Laurent.lean)) and the formula for Laurent series $H$ is
  `COMB.PowerSeries.coeff_substOfIsUnit_of_eq_X_mul_subst`
  ([LaurentAlgebra.lean](COMB/LagrangeInversion/LaurentAlgebra.lean)). Hypotheses: existence
  and uniqueness of $f$ hold over any commutative ring.

* **3.2. Second form.** `COMB.PowerSeries.coeff_subst_mul_of_eq_X_mul_subst` in
  [General.lean](COMB/LagrangeInversion/General.lean). Form: the quotient by $1-x\varphi'(f)$ is
  written as the product with a series $D$ satisfying $D\,(1-x\varphi'(f))=1$. Hypotheses: the
  identity holds over any commutative ring.

* **3.3. Residue form (Lagrange–Bürmann).** `COMB.PowerSeries.lagrange_burmann` in
  [Basic.lean](COMB/LagrangeInversion/Basic.lean), with the compositional inverse given by
  Mathlib's `PowerSeries.substInvOfIsUnit`. Hypotheses: the field need not have
  characteristic $0$.

* **3.4. Multivariate Lagrange inversion (Good).** Existence and uniqueness of the family $f$
  is `COMB.MvPowerSeries.existsUnique_eq_X_mul_subst`, for arbitrary $\varphi_i$
  ([MultivariateExistence.lean](COMB/LagrangeInversion/MultivariateExistence.lean)). The
  Lagrange–Good formula is `COMB.MvPowerSeries.coeff_subst_eq_coeff_mul_det` in
  [Multivariate.lean](COMB/LagrangeInversion/Multivariate.lean), with the matrix
  `COMB.MvPowerSeries.lagrangeGoodMatrix`, over a commutative ring.

* **3.5. Cycle lemma (Raney).** The two counting statements are
  `COMB.List.card_filter_partialSumsPos_rotate_eq_one` and
  `COMB.List.card_filter_partialSumsPos_rotate_eq` in
  [CycleLemma.lean](COMB/LagrangeInversion/CycleLemma.lean). The weighted consequence is
  `COMB.nsmul_sum_filter_partialSumsPos_eq`, and its application to 3.1 is
  `COMB.PowerSeries.coeff_pow_eq_sum_filter_partialSumsPos`
  ([CycleLemmaWeighted.lean](COMB/LagrangeInversion/CycleLemmaWeighted.lean)).

## 4. Generating functions and the symbolic method

Statements: [GAPS.md](GAPS.md#4-generating-functions-and-the-symbolic-method).

* **4.2. Rational generating functions.** In
  [Rational.lean](COMB/GeneratingFunctions/Rational.lean): the equivalence with $P/Q$ is
  `COMB.PowerSeries.exists_mk_eq_mul_inv_iff` (with the division-free form
  `COMB.PowerSeries.exists_mul_mk_eq_iff` over a commutative ring); the characteristic
  polynomial of the attached recurrence is the reversal of $Q$,
  `COMB.LinearRecurrence.charPoly_ofDenominator`; the exponential-polynomial form is
  `COMB.PowerSeries.exists_mk_eq_mul_inv_iff_exists_eq_sum_eval_mul_pow`; and the polynomial
  case is `COMB.PowerSeries.exists_mk_eval_eq_mul_inv_one_sub_X_pow`. Hypotheses: the
  equivalence with $P/Q$ needs only $Q(0)\ne0$ rather than $Q(0)=1$, and the
  exponential-polynomial form holds over any field of characteristic $0$ for $Q$ given as
  $\prod_i(1-\gamma_ix)^{d_i}$, without algebraic closure.

* **4.3. Inclusion–exclusion and binomial inversion.** In
  [Inversion.lean](COMB/GeneratingFunctions/Inversion.lean): subset inversion is
  `COMB.Finset.sum_superset_eq_iff` (with the subset form `COMB.Finset.sum_subset_eq_iff`),
  binomial inversion is `COMB.sum_choose_eq_iff`, its exponential-generating-function form is
  `COMB.PowerSeries.sum_choose_eq_iff_egf_eq`, and the generating function of the derangements is
  `COMB.PowerSeries.one_sub_X_mul_egf_numDerangements`. Form: the last is stated as
  $(1-x)D(x)=e^{-x}$.

* **4.4. Möbius inversion.** In [Mobius.lean](COMB/GeneratingFunctions/Mobius.lean): the
  forward direction without a bottom element is
  `COMB.IncidenceAlgebra.moebius_inversion_of_locallyFiniteOrderBot`, and both directions
  together are `COMB.IncidenceAlgebra.sum_Iic_eq_iff`. The Boolean lattice is
  `COMB.IncidenceAlgebra.mu_finset`, the divisor lattice is `COMB.PNatDvd.mu_apply`, and the
  lattice of set partitions is `COMB.Finpartition.mu_bot_top`, with the general interval
  `COMB.Finpartition.mu_bot_eq_muProd`. Form: the set-partition value is stated for an
  $(n+1)$-element set as $\mu(\hat0,\hat1)=(-1)^nn!$.

* **4.5. Exponential formula.** In
  [ExponentialFormula.lean](COMB/GeneratingFunctions/ExponentialFormula.lean), with the sums
  over set partitions `COMB.setPartitionSum`: the exponential formula is
  `COMB.PowerSeries.egf_setPartitionSum_one`, the block-weighted form is
  `COMB.PowerSeries.egf_setPartitionSum_pow`, and the compositional formula is
  `COMB.PowerSeries.egf_setPartitionSum`. Form: the weighted form is stated for an arbitrary
  element $y$ of the coefficient algebra, which gives the bivariate form over a polynomial ring.
  Hypotheses: the compositional formula holds without the normalization $f(0)=1$.

* **4.6. Labelled constructions.** Labelled classes are `COMB.LabelledClass`, in
  [Labelled.lean](COMB/GeneratingFunctions/Labelled.lean). The exponential generating functions
  of the constructions are `COMB.LabelledClass.egf_sum`, `COMB.LabelledClass.egf_prod`,
  `COMB.LabelledClass.egf_seq`, `COMB.LabelledClass.egf_set` and `COMB.LabelledClass.egf_cyc`.

* **4.7. Unlabelled constructions.** Combinatorial classes are `COMB.CombinatorialClass`, in
  [Unlabelled.lean](COMB/GeneratingFunctions/Unlabelled.lean). The constructions are
  `COMB.CombinatorialClass.ogf_seq`, `COMB.CombinatorialClass.hasProd_ogf_mset` and
  `COMB.CombinatorialClass.ogf_mset_eq_exp`, `COMB.CombinatorialClass.hasProd_ogf_pset` and
  `COMB.CombinatorialClass.ogf_pset_eq_exp`, and `COMB.CombinatorialClass.ogf_cyc`. The
  necklace count by Burnside's lemma is `COMB.Necklace.card_necklaces_mul_eq_sum_totient` in
  [Necklace.lean](COMB/GeneratingFunctions/Necklace.lean).

## 5. Binomial coefficients and finite differences

Statements: [GAPS.md](GAPS.md#5-binomial-coefficients-and-finite-differences).

* **5.4. Difference operator.** Newton's formula as an identity of polynomials over a
  commutative $\mathbb Q$-algebra is `COMB.Polynomial.eq_sum_fwdDiff_iter_smul_choose`, with the
  evaluated form `COMB.Polynomial.eval_eq_sum_fwdDiff_iter_mul_choose`, in
  [Newton.lean](COMB/FiniteDifferences/Newton.lean).

* **5.6. Integer-valued polynomials.**
  `COMB.Polynomial.forall_eval_intCast_iff_exists_eq_sum_zsmul_choose` in
  [IntegerValued.lean](COMB/FiniteDifferences/IntegerValued.lean), over any commutative
  $\mathbb Q$-algebra. Hypotheses: for the converse, integer values at the natural numbers
  suffice (`COMB.Polynomial.exists_eq_sum_zsmul_choose_of_forall_eval_natCast`).

## 6. Hypergeometric summation

Statements: [GAPS.md](GAPS.md#6-hypergeometric-summation).

* **6.1. Chu–Vandermonde.** In [ChuVandermonde.lean](COMB/Hypergeometric/ChuVandermonde.lean):
  the terminating identity in the notation of Mathlib's ${}_2F_1$ is
  `COMB.ordinaryHypergeometric_neg_natCast_one`, over a field of characteristic $0$; Gauss's
  summation theorem is `COMB.Complex.ordinaryHypergeometric_one`, with convergence at $z=1$
  `COMB.Complex.summable_norm_ordinaryHypergeometricCoefficient`.
  The terminating identity is also Tau Ceti's `TauCeti.ordinaryHypergeometric_neg_nat_one`.

* **6.2. Pfaff–Saalschütz.** `COMB.pfaff_saalschutz` in
  [PfaffSaalschutz.lean](COMB/Hypergeometric/PfaffSaalschutz.lean), over a field of
  characteristic $0$, with the identity with denominators cleared over any commutative ring
  `COMB.sum_choose_mul_ascPochhammer_eq`. Form: the ${}_3F_2$ is written out as its terminating
  sum. Hypotheses: only the right-hand denominators $(c)_n$ and $(c-a-b)_n$ are assumed nonzero;
  this implies that the denominators on the left are nonzero.

* **6.3. Gosper's algorithm.** In [Gosper.lean](COMB/Hypergeometric/Gosper.lean), with
  hypergeometric terms `COMB.IsHypergeometricTerm`: the rationality of $z_k/t_k$ is
  `COMB.IsHypergeometricTerm.exists_eval_mul_eq_eval_mul`; the Gosper–Petkovšek representation
  is `COMB.Gosper.exists_representation`; soundness is `COMB.Gosper.sub_eq_of_eq`; completeness,
  the existence of a polynomial solution of Gosper's equation, is
  `COMB.Gosper.exists_polynomial_solution`; and the degree bound is
  `COMB.Gosper.natDegree_le_or_eq`. Form: rational functions are pairs of polynomials and
  identities are stated with denominators cleared at every $k\in\mathbb N$.

* **6.4. Zeilberger's creative telescoping.** Proper hypergeometric terms are
  `COMB.ProperHypergeometricTerm`, in
  [ProperHypergeometric.lean](COMB/Hypergeometric/ProperHypergeometric.lean). The existence of a
  telescoper is `COMB.ProperHypergeometricTerm.exists_telescoper`, and the recurrence for the
  sums $f(n)$ is `COMB.sum_mul_finsum_eq_zero_of_telescoping`, both in
  [Zeilberger.lean](COMB/Hypergeometric/Zeilberger.lean); Sister Celine's theorem
  `COMB.ProperHypergeometricTerm.exists_annihilator`
  ([SisterCeline.lean](COMB/Hypergeometric/SisterCeline.lean)) supplies the annihilating
  operator. Form: the telescoping relation is stated as an identity of rational functions in
  $n,k$ after division by $F(n,k)$.

* **6.5. Wilf–Zeilberger pairs.** `COMB.IsWZPair.hasSum_symmetricIcc_eq` and
  `COMB.IsWZPair.tsum_eq` in [WilfZeilberger.lean](COMB/Hypergeometric/WilfZeilberger.lean),
  with WZ pairs `COMB.IsWZPair`. Form: convergence of $\sum_kF(n,k)$ is taken as convergence of
  the symmetric partial sums $\sum_{|k|\le N}$; the second theorem is the unconditional version.

## 7. Stirling numbers

Statements: [GAPS.md](GAPS.md#7-stirling-numbers).

* **7.1. Recurrences.** `COMB.card_perm_eq_stirlingFirst` (permutations of an $n$-element type
  by number of cycles) and `COMB.card_finpartition_eq_stirlingSecond` (partitions of an
  $n$-element finset by number of blocks), in [Counting.lean](COMB/Stirling/Counting.lean).
  Form: the counts are identified with Mathlib's numbers, whose definitions are the
  recurrences.

* **7.2. Connection with factorial powers.** In [Basic.lean](COMB/Stirling/Basic.lean):
  `COMB.ascPochhammer_eq_sum_stirlingFirst`, `COMB.descPochhammer_eq_sum_signedStirlingFirst`
  with the signed numbers `COMB.signedStirlingFirst`, and
  `COMB.X_pow_eq_sum_stirlingSecond_mul_ascPochhammer`.

* **7.3. Orthogonality.** `COMB.sum_stirlingSecond_mul_signedStirlingFirst` and
  `COMB.sum_signedStirlingFirst_mul_stirlingSecond`, with the matrix forms
  `COMB.stirlingSecondMatrix_mul_signedStirlingFirstMatrix` and
  `COMB.signedStirlingFirstMatrix_mul_stirlingSecondMatrix`, in
  [Basic.lean](COMB/Stirling/Basic.lean).

* **7.4. Explicit formula.** `COMB.stirlingSecond_eq_inv_factorial_mul_sum`, with the
  division-free form `COMB.factorial_mul_stirlingSecond_eq_sum` in any ring
  ([Basic.lean](COMB/Stirling/Basic.lean)); the surjection count is `COMB.card_surjective_eq`
  ([Counting.lean](COMB/Stirling/Counting.lean)).

* **7.5. Generating functions.** In
  [GeneratingFunction.lean](COMB/Stirling/GeneratingFunction.lean):
  `COMB.PowerSeries.mk_stirlingSecond_eq`, `COMB.PowerSeries.mk_stirlingFirst_eq`,
  `COMB.PowerSeries.mk_stirlingSecond_mul_prod`, and the bivariate forms
  `COMB.PowerSeries.mk_sum_stirlingFirst_eq` and `COMB.PowerSeries.mk_sum_stirlingSecond_eq`.
  Form: the ordinary generating function is stated multiplied by $(1-x)\cdots(1-kx)$, over any
  commutative ring; the bivariate forms are stated for an arbitrary element $y$ of the
  $\mathbb Q$-algebra, with $(1-x)^{-y}$ written as $\exp(y\log\frac1{1-x})$, and give the forms
  in two variables over a polynomial ring.

* **7.9. Eulerian numbers.** In [Eulerian.lean](COMB/Stirling/Eulerian.lean), with the
  Eulerian numbers `COMB.eulerian` defined by their recurrence: the count of permutations by
  descents is `COMB.card_descents_eq_eulerian`; Worpitzky's identity is
  `COMB.pow_eq_sum_eulerian_mul_choose`, in any binomial ring; the expansion of
  $m!\left\{{n\atop m}\right\}$ is `COMB.factorial_mul_stirlingSecond_eq_sum_eulerian`; and the
  generating function of the power sequences is `COMB.PowerSeries.one_sub_X_pow_mul_mk_pow`.
  Form: the last is stated multiplied by $(1-x)^{d+1}$.

## 8. Bell numbers and Bell polynomials

Statements: [GAPS.md](GAPS.md#8-bell-numbers-and-bell-polynomials).

* **8.1. Bell numbers.** In [Basic.lean](COMB/Bell/Basic.lean): $\varpi_n=\sum_k
  \left\{{n\atop k}\right\}$ is `COMB.bell_eq_sum_stirlingSecond`, the exponential generating
  function is `COMB.PowerSeries.mk_bell`, and Dobiński's formula is
  `COMB.bell_eq_exp_neg_one_mul_tsum`. The set-partition count is `COMB.card_finpartition_eq_bell`
  in [Counting.lean](COMB/Stirling/Counting.lean).

* **8.3. Partial Bell polynomials.** The polynomials are `COMB.MvPolynomial.partialBell`, in
  [Polynomial.lean](COMB/Bell/Polynomial.lean). The multinomial formula is
  `COMB.MvPolynomial.partialBell_eq_sum_partition`, the sum over set partitions is
  `COMB.MvPolynomial.partialBell_eq_sum_finpartition`, the generating function is
  `COMB.MvPolynomial.mk_partialBell`, homogeneity is
  `COMB.MvPolynomial.isHomogeneous_partialBell`, and the scaling identity is
  `COMB.MvPolynomial.aeval_partialBell_mul_pow`. Form: the polynomials are defined by the
  recurrence obtained by removing the block of the last element, and the multinomial
  coefficients appear as Mathlib's `Multiset.bell`.

* **8.5. Faà di Bruno formula.** In [FaaDiBruno.lean](COMB/Bell/FaaDiBruno.lean):
  `COMB.PowerSeries.factorial_mul_coeff_subst`, `COMB.PowerSeries.aeval_partialBell_subst` and
  `COMB.PowerSeries.bellMatrix_subst`. Form: the Bell-matrix identity is stated for the
  truncated $N\times N$ matrices, for every $N$.

* **8.6. Complete Bell polynomials and cumulants.** The complete Bell polynomials are
  `COMB.MvPolynomial.completeBell`, with the generating function
  `COMB.MvPolynomial.mk_completeBell` and the recurrence `COMB.MvPolynomial.completeBell_succ`
  ([Polynomial.lean](COMB/Bell/Polynomial.lean)). The moment–cumulant relations are
  `COMB.PowerSeries.moment_eq_aeval_completeBell` and
  `COMB.PowerSeries.cumulant_eq_sum_partialBell` ([FaaDiBruno.lean](COMB/Bell/FaaDiBruno.lean)).
  Hypotheses: the cumulant formula is stated for all $n\ge0$, both sides vanishing at $n=0$.

* **8.7. Touchard congruence.** `COMB.bell_add_prime_modEq` in
  [Basic.lean](COMB/Bell/Basic.lean).

## 9. Lah numbers, rising and falling factorials

Statements: [GAPS.md](GAPS.md#9-lah-numbers-rising-and-falling-factorials).

* **9.1. Lah numbers.** The Lah numbers `COMB.lahNumber` are defined by their recurrence in
  [Basic.lean](COMB/Lah/Basic.lean), with the closed form `COMB.lahNumber_eq` and the recurrence
  `COMB.lahNumber_succ_left`. The count of partitions into linearly ordered blocks is
  `COMB.card_orderedFinpartition_eq_lahNumber` in [Counting.lean](COMB/Lah/Counting.lean).

* **9.2. Connection between rising and falling factorials.** In
  [Basic.lean](COMB/Lah/Basic.lean): `COMB.ascPochhammer_eq_sum_lahNumber_mul_descPochhammer`,
  `COMB.descPochhammer_eq_sum_lahNumber_mul_ascPochhammer`, the inverse relation
  `COMB.sum_neg_one_pow_mul_lahNumber_mul_lahNumber`, the involution
  `COMB.sum_signedLah_mul_signedLah`, and the Stirling product formula
  `COMB.lahNumber_eq_sum_stirlingFirst_mul_stirlingSecond`.

## 10. Integer partitions

Statements: [GAPS.md](GAPS.md#10-integer-partitions).

* **10.4. Jacobi triple product.** `COMB.PowerSeries.coeff_prod_jacobiTriple_eventually_eq` in
  [JacobiTripleProduct.lean](COMB/Partitions/JacobiTripleProduct.lean), in the ring of power
  series in $q$ over the Laurent polynomials in $z$, with the theta series
  `COMB.PowerSeries.jacobiThetaSeries`. Form: convergence of the product is stated
  coefficientwise, each coefficient of the partial products being eventually that of the theta
  series.

* **10.5. Gaussian binomial coefficients.** The coefficients `COMB.Polynomial.gaussianBinomial`
  are defined by the $q$-Pascal recursion in
  [GaussianBinomial.lean](COMB/Partitions/GaussianBinomial.lean), with the $q$-Pochhammer symbol
  `COMB.qPochhammer` ([QPochhammer.lean](COMB/Partitions/QPochhammer.lean)). The quotient formula
  is `COMB.Polynomial.qPochhammer_mul_qPochhammer_mul_gaussianBinomial`, nonnegativity is
  `COMB.Polynomial.coeff_gaussianBinomial_nonneg`, the partition interpretation is
  `COMB.Polynomial.coeff_gaussianBinomial`, the recurrence is
  `COMB.Polynomial.gaussianBinomial_succ_succ`, and the finite $q$-binomial theorem is
  `COMB.Polynomial.prod_one_add_X_pow_mul_X`. Form: the quotient formula is stated multiplied
  through by $(q;q)_k(q;q)_{n-k}$.

* **10.6. $q$-binomial theorem and Euler's identities.** In
  [QBinomialTheorem.lean](COMB/Partitions/QBinomialTheorem.lean):
  `COMB.PowerSeries.mk_qPochhammer_mul_tprod`,
  `COMB.PowerSeries.mk_inverse_qPochhammer_mul_tprod` and
  `COMB.PowerSeries.hasProd_one_add_C_mul_X`. Form: the series are taken in $R[[q]][[z]]$ with
  $a\in R[[q]]$, and the first two identities are stated multiplied by $(z;q)_\infty$.

* **10.7. Rogers–Ramanujan identities.** In
  [RogersRamanujan.lean](COMB/Partitions/RogersRamanujan.lean): the series–product identities
  `COMB.PowerSeries.hasProd_rogersRamanujan_first` and
  `COMB.PowerSeries.hasProd_rogersRamanujan_second`, and the partition identities
  `COMB.Nat.Partition.card_gapTwo_eq_card_restricted` and
  `COMB.Nat.Partition.card_gapTwo_two_le_eq_card_restricted`. Bailey's lemma
  `COMB.sum_pow_mul_baileyBeta` is in [Bailey.lean](COMB/Partitions/Bailey.lean).

* **10.8. Divisor sums.** `COMB.Nat.Partition.mul_card_eq_sum_sigma_mul_card` in
  [DivisorSum.lean](COMB/Partitions/DivisorSum.lean), proved combinatorially.

* **10.9. Self-conjugate partitions and Durfee squares.** The bijective count is
  `COMB.Nat.Partition.card_selfConjugates_eq_card_oddDistincts` and the generating function
  `COMB.Nat.Partition.hasProd_selfConjugates`, in
  [SelfConjugate.lean](COMB/Partitions/SelfConjugate.lean). The Durfee-square identity is
  `COMB.PowerSeries.hasSum_durfee` in [Durfee.lean](COMB/Partitions/Durfee.lean).

## 11. Finite operator calculus, Appell and Sheffer sequences

Statements: [GAPS.md](GAPS.md#11-finite-operator-calculus-appell-and-sheffer-sequences).

* **11.1. Shift-invariant operators.** In
  [ShiftInvariant.lean](COMB/UmbralCalculus/ShiftInvariant.lean), with the action
  `COMB.PowerSeries.evalDeriv` of $K[[t]]$ through $D$ and the indicator `COMB.indicator`: the
  representation is `COMB.evalDeriv_indicator` with uniqueness `COMB.existsUnique_evalDeriv_eq`,
  the algebra isomorphism is `COMB.shiftInvariantEquiv`, and the two examples are
  `COMB.taylor_eq_evalDeriv_exp` and `COMB.taylor_one_sub_one_eq_evalDeriv`.

* **11.2. Delta operators and basic sequences.** In
  [BasicSequence.lean](COMB/UmbralCalculus/BasicSequence.lean), with `COMB.IsDeltaOperator` and
  `COMB.IsBasicSequence`: the characterization through $f$ is
  `COMB.isDeltaOperator_evalDeriv_iff`, existence and uniqueness of basic sequences is
  `COMB.IsDeltaOperator.existsUnique_isBasicSequence`, and the examples are
  `COMB.isBasicSequence_X_pow`, `COMB.isBasicSequence_descPochhammer`,
  `COMB.isBasicSequence_ascPochhammer` and `COMB.isBasicSequence_touchard`, with the Abel pair
  `COMB.isBasicSequence_abelPolynomial` in [Abel.lean](COMB/UmbralCalculus/Abel.lean).

* **11.3. Sequences of binomial type.** The characterization is `COMB.isBinomialType_iff` in
  [BinomialType.lean](COMB/UmbralCalculus/BinomialType.lean), with `COMB.IsBinomialType`; the
  generating function is `COMB.IsBasicSequence.egf_eq`
  ([BasicSequence.lean](COMB/UmbralCalculus/BasicSequence.lean)).

* **11.4. Expansion theorem.** `COMB.IsDeltaOperator.expansion` in
  [Expansion.lean](COMB/UmbralCalculus/Expansion.lean). Form: the identity is stated on each
  polynomial $r$, where only the terms $k\le\deg r$ contribute.

* **11.5. Transfer formula.** In [Expansion.lean](COMB/UmbralCalculus/Expansion.lean), with the
  Pincherle derivative `COMB.pincherle`: `COMB.IsBasicSequence.eq_X_mul_inv_pow`,
  `COMB.IsBasicSequence.eq_pincherle_mul_inv_pow` and
  `COMB.IsBasicSequence.succ_eq_X_mul_pincherle_inv`.

* **11.6. Sheffer sequences.** In [Sheffer.lean](COMB/UmbralCalculus/Sheffer.lean), with
  `COMB.IsShefferSequence` defined by the generating function: the equivalence with
  $s_n=S^{-1}p_n$ is `COMB.isShefferSequence_iff_exists_evalDeriv`, the value of $A$ is
  `COMB.egf_evalDeriv_inv`, the lowering criterion is `COMB.isShefferSequence_of_apply_succ`,
  and the Sheffer identity is `COMB.IsShefferSequence.eval_add`.

* **11.7. Appell sequences.** In [Sheffer.lean](COMB/UmbralCalculus/Sheffer.lean), with
  `COMB.IsAppell`: the characterizations are `COMB.isAppell_iff_isShefferSequence`,
  `COMB.isAppell_iff_egf` and `COMB.isAppell_iff_eval`; the examples are
  `COMB.isAppell_bernoulli` with `COMB.egf_bernoulli`, `COMB.isAppell_euler` with
  `COMB.egf_euler`, and `COMB.isAppell_hermite` with `COMB.egf_hermite`. The group isomorphism is
  `COMB.ShefferGroup.appellEquiv` in [Composition.lean](COMB/UmbralCalculus/Composition.lean).

* **11.8. Connection constants.** The general formula is
  `COMB.IsBasicSequence.eq_sum_connection` in
  [Connection.lean](COMB/UmbralCalculus/Connection.lean), with the Stirling numbers of both kinds
  as connection constants in `COMB.X_pow_eq_sum_stirlingSecond_smul_descPochhammer` and
  `COMB.descPochhammer_eq_sum_stirlingFirst_smul_X_pow`. The Lah numbers arise from the pair of
  rising and falling factorials in `COMB.ascPochhammer_eq_sum_lahNumber_mul_descPochhammer`
  ([Basic.lean](COMB/Lah/Basic.lean)) and as the connection array
  `COMB.expRiordanArray_one_X_mul_mk_one_eq_lahNumber`
  ([Exponential.lean](COMB/RiordanArray/Exponential.lean)).

* **11.9. Abel identities.** In [Abel.lean](COMB/UmbralCalculus/Abel.lean), with the Abel
  polynomials `COMB.abelPolynomial`: the basic sequence of $DE^z$ is
  `COMB.isBasicSequence_abelPolynomial`, the binomial identity is
  `COMB.eval_add_abelPolynomial` (with `COMB.isBinomialType_abelPolynomial`), and Abel's
  identity is `COMB.add_pow_eq_sum_abelPolynomial`, through the Sheffer sequence
  `COMB.isShefferSequence_X_sub_C_pow`.

* **11.11. Umbral composition.** In [Composition.lean](COMB/UmbralCalculus/Composition.lean),
  with `COMB.umbralComp` ([RowPolynomial.lean](COMB/UmbralCalculus/RowPolynomial.lean)): the
  generating-function law is `COMB.egf_umbralComp`; the group of Sheffer sequences is
  `COMB.ShefferGroup`, whose law is umbral composition by `COMB.ShefferGroup.seq_mul`; and the
  binomial-type subgroup is `COMB.ShefferGroup.binomialTypeSubgroup`, characterized by
  `COMB.ShefferGroup.mem_binomialTypeSubgroup`.

## 12. Riordan arrays

Statements: [GAPS.md](GAPS.md#12-riordan-arrays).

* **12.1. Riordan arrays.** The arrays are `COMB.riordanArray`, and the fundamental theorem is
  `COMB.sum_riordanArray_mul_coeff`, in [Basic.lean](COMB/RiordanArray/Basic.lean).
  Hypotheses: only $h(0)=0$ is assumed.

* **12.2. Riordan group.** In [Basic.lean](COMB/RiordanArray/Basic.lean): the product of arrays
  is `COMB.sum_riordanArray_mul_riordanArray`; the group `COMB.RiordanGroup` of proper arrays
  acts by matrix multiplication by `COMB.RiordanGroup.toArray_mul`,
  `COMB.RiordanGroup.toArray_one` and `COMB.RiordanGroup.toArray_injective`; the inverse is
  `COMB.RiordanGroup.h_inv` with `COMB.RiordanGroup.d_inv_mul_subst`; and the subgroups are
  given by `COMB.RiordanGroup.appellEquiv` and `COMB.RiordanGroup.lagrangeEquiv`. Form: the group
  is constructed as a semidirect product and mapped injectively to lower triangular matrices;
  the inverse formula is stated as $d'\cdot d(\bar h)=1$.

* **12.3. A- and Z-sequences.** In [ASequence.lean](COMB/RiordanArray/ASequence.lean): Rogers'
  characterization is `COMB.exists_toArray_eq_iff_exists_aSequence`, the Z-sequence is
  `COMB.RiordanGroup.existsUnique_zSequence`, and the relations $h=tA(h)$ and
  $d=d(0)/(1-tZ(h))$ are `COMB.RiordanGroup.h_eq_X_mul_subst_of_aSequence` and
  `COMB.RiordanGroup.d_mul_one_sub_X_mul_subst_of_zSequence`. Form: the second relation is
  stated multiplied by $1-tZ(h)$.

* **12.5. Exponential Riordan arrays.** In [Exponential.lean](COMB/RiordanArray/Exponential.lean),
  with `COMB.expRiordanArray`: the product law is `COMB.sum_expRiordanArray_mul_expRiordanArray`,
  the group is given by `COMB.RiordanGroup.toExpArray_mul`, `COMB.RiordanGroup.toExpArray_one`
  and `COMB.RiordanGroup.toExpArray_injective`, and the examples are
  `COMB.expRiordanArray_exp_X`, `COMB.expRiordanArray_one_exp_sub_one`,
  `COMB.expRiordanArray_one_neg_rescale_log` and
  `COMB.expRiordanArray_one_X_mul_mk_one_eq_lahNumber`. The Sheffer correspondence is
  `COMB.egf_rowPolynomial_expRiordanArray` and
  `COMB.isShefferSequence_rowPolynomial_expRiordanArray`
  ([Sheffer.lean](COMB/RiordanArray/Sheffer.lean)), and the isomorphism with the group of Sheffer
  sequences is `COMB.RiordanGroup.shefferEquiv`
  ([Composition.lean](COMB/UmbralCalculus/Composition.lean)), compatible with umbral composition
  by `COMB.RiordanGroup.rowPolynomial_toExpArray_mul`.

## 13. Bernoulli numbers and polynomials

Statements: [GAPS.md](GAPS.md#13-bernoulli-numbers-and-polynomials).

* **13.6. Stirling numbers.** `COMB.bernoulli_eq_sum_stirlingSecond` in
  [Stirling.lean](COMB/Bernoulli/Stirling.lean), for Mathlib's Bernoulli numbers with
  $B_1=-\tfrac12$ and Mathlib's Stirling numbers, whose counting meaning is 7.1.

* **13.7. Higher-order Bernoulli polynomials.** In
  [HigherOrder.lean](COMB/Bernoulli/HigherOrder.lean), with the power
  `COMB.bernoulliPowerSeriesPow` and the polynomials `COMB.Polynomial.higherOrderBernoulli`: the
  generating function is `COMB.Polynomial.higherOrderBernoulli_generating_function`, the
  addition formula is `COMB.Polynomial.eval_add_higherOrderBernoulli_add`, and the closed form of
  $B_n^{(n+1)}$ is `COMB.Polynomial.higherOrderBernoulli_natCast_succ_self`.

## 14. Euler numbers and polynomials

Statements: [GAPS.md](GAPS.md#14-euler-numbers-and-polynomials).

* **14.1. Definition.** In [Basic.lean](COMB/Euler/Basic.lean): the Euler numbers
  `COMB.eulerNumber`, integers by definition, with the generating function
  `COMB.eulerNumberPowerSeries_mul_exp_add_exp_neg`; the Euler polynomials
  `COMB.Polynomial.euler` with `COMB.Polynomial.euler_generating_function`; the relation
  `COMB.eulerNumber_eq_two_pow_mul_eval`; and the values `COMB.eulerNumber_zero`,
  `COMB.eulerNumber_two`, `COMB.eulerNumber_four` and `COMB.eulerNumber_of_odd`. Form: the
  Euler numbers are defined as integers by the recurrence from
  $\cosh t\cdot\mathop{\mathrm{sech}}t=1$, and the generating functions are stated multiplied
  by $e^t+e^{-t}$ and by $e^t+1$.

* **14.2. Appell property, difference equation and symmetry.** In
  [Basic.lean](COMB/Euler/Basic.lean): `COMB.Polynomial.derivative_euler`,
  `COMB.Polynomial.euler_comp_X_add_one_add`, `COMB.Polynomial.euler_comp_one_sub_X` and
  `COMB.Polynomial.euler_def`.

* **14.4. Relation to Bernoulli polynomials.** `COMB.Polynomial.euler_eq_bernoulli` and
  `COMB.Polynomial.euler_eval_zero` in [Bernoulli.lean](COMB/Euler/Bernoulli.lean). Form: the
  identities are stated for $E_n$ with $n+1$ in place of $n\ge1$.

* **14.6. Alternating permutations.** In [Alternating.lean](COMB/Euler/Alternating.lean), with
  the zigzag numbers `COMB.zigzagNumber`: André's theorem is `COMB.zigzagPowerSeries_mul_cos`,
  and the secant and tangent numbers are `COMB.zigzagNumber_two_mul` and
  `COMB.zigzagNumber_two_mul_add_one`. Form: the generating function is stated as
  $(\sum_nA_nx^n/n!)\cos x=1+\sin x$ over any $\mathbb Q$-algebra, and the tangent numbers are
  indexed by $2n+1$ with $n\ge0$.

* **14.7. Dirichlet beta values.** `COMB.tendsto_sum_range_dirichletBeta_two_mul_add_one` for
  every $n\ge0$, as the limit of the partial sums, and `COMB.hasSum_dirichletBeta_two_mul_add_one`
  for the absolutely convergent case $n\ge1$, in
  [DirichletBeta.lean](COMB/Euler/DirichletBeta.lean).

## 15. Catalan numbers and tree series

Statements: [GAPS.md](GAPS.md#15-catalan-numbers-and-tree-series).

* **15.2. Catalan families.** Plane trees are counted by `COMB.PlaneTree.card_ofNumVertices_succ`
  ([PlaneTree.lean](COMB/Catalan/PlaneTree.lean)); triangulations by
  `COMB.Polygon.card_triangulations`, $231$-avoiding permutations by
  `COMB.Equiv.Perm.card_avoids231`, and standard Young tableaux of shape $(n,n)$ by
  `COMB.standardCount_rect_two` ([Families.lean](COMB/Catalan/Families.lean)).

* **15.3. Ballot numbers and Narayana numbers.** In [Ballot.lean](COMB/Catalan/Ballot.lean): the
  ballot theorem is `COMB.card_filter_partialSumsPos_ballotSequences`, the count of Dyck paths by
  peaks is `COMB.card_filter_numPeaks_eq_narayana`, and the sum is
  `COMB.sum_narayana_eq_catalan`. Form: the ballot count is stated multiplied by $a+b$.

* **15.4. Fuss–Catalan numbers.** In [FussCatalan.lean](COMB/Catalan/FussCatalan.lean): the
  series $C_s$ is `COMB.fussCatalanSeries`, with `COMB.fussCatalanSeries_eq` and uniqueness
  `COMB.eq_fussCatalanSeries`; the coefficients of its powers are
  `COMB.coeff_fussCatalanSeries_rpow` and `COMB.coeff_fussCatalanSeries_rpow_of_ne_zero`; and the
  count of $s$-ary trees is `COMB.SAryTree.natCard_numInternal_eq`. Hypotheses: the exponent $r$
  ranges over any field of characteristic $0$.

* **15.5. Plane trees and Lagrange inversion.** In [PlaneTree.lean](COMB/Catalan/PlaneTree.lean):
  the weighted expansion is `COMB.PlaneTree.coeff_eq_sum_weight`, for arbitrary $\varphi$ over a
  commutative ring, and the degree-sequence count is
  `COMB.PlaneTree.natCast_mul_card_filter_outDegrees_eq`. Form: the count is stated multiplied by
  $n$.

* **15.6. Labelled trees.** In [LabelledTree.lean](COMB/Catalan/LabelledTree.lean): Cayley's
  formula is `COMB.natCard_isTree`, the rooted trees are `COMB.natCard_isTree_root`, the tree
  function `COMB.treeFunction` satisfies `COMB.treeFunction_eq`, the degree-sequence count is
  `COMB.natCard_isTree_degree`, and the rooted forests are `COMB.natCard_isRootedForest` and
  `COMB.mul_natCard_isRootedForest_roots`. Form: the count $p$ of forests with roots
  $1,\ldots,k$ is stated as $n\cdot p=k\,n^{n-k}$, which includes $k=n$.

* **15.7. Unlabelled trees (Pólya, Otter).** In
  [UnlabelledTree.lean](COMB/Catalan/UnlabelledTree.lean), with the generating functions
  `COMB.rootedTreeSeries` and `COMB.freeTreeSeries`: Pólya's
  equation is `COMB.rootedTreeSeries_eq` and Otter's formula is `COMB.freeTreeSeries_eq`.

## 16. Coefficient asymptotics

Statements: [GAPS.md](GAPS.md#16-coefficient-asymptotics).

* **16.1. Exponential growth.** Pringsheim's theorem is
  `COMB.not_exists_analyticAt_eventuallyEq_tsum` in
  [Pringsheim.lean](COMB/Asymptotics/Pringsheim.lean).

* **16.2. Meromorphic functions.** `COMB.exists_isBigO_coeff_sub_sum_eval_mul_inv_pow` in
  [Meromorphic.lean](COMB/Asymptotics/Meromorphic.lean). Form: $f$ is analytic at every point
  of the closed disc outside a finite set $S$ and has a pole of order $r_\alpha\ge1$ at each
  $\alpha\in S$. Hypotheses: the poles need not lie in the open disc $|z|<R$.

* **16.3. Singularity analysis.** The coefficient asymptotic of $(1-z)^{-\alpha}$ is
  `COMB.isEquivalent_choose_add_sub_one` in
  [SingularityAnalysis.lean](COMB/Asymptotics/SingularityAnalysis.lean), with the $\Delta$-domain
  `COMB.deltaDomain`. The transfer theorems are `COMB.isBigO_coeff_of_isBigO_one_sub_cpow`,
  `COMB.isLittleO_coeff_of_isLittleO_one_sub_cpow` and
  `COMB.isEquivalent_coeff_of_isEquivalent_one_sub_cpow` in
  [Transfer.lean](COMB/Asymptotics/Transfer.lean). Form: the first claim is stated for the
  coefficients $\binom{\alpha+n-1}n$ of $(1-z)^{-\alpha}$.

* **16.4. Implicit tree functions.** `COMB.isEquivalent_coeff_of_eq_X_mul_subst` in
  [TreeFunction.lean](COMB/Asymptotics/TreeFunction.lean), with the examples
  `COMB.isEquivalent_catalan` and `COMB.isEquivalent_pow_sub_one_div_factorial`. Form: $\varphi$
  is given by its real coefficient sequence and $y$ is the formal solution of $y=z\varphi(y)$.
  Hypotheses: $\varphi$ is not assumed to be non-affine; the other hypotheses force it.

* **16.5. Stirling's formula.** `COMB.isBigO_log_factorial_sub_stirlingSeries` in
  [StirlingSeries.lean](COMB/Asymptotics/StirlingSeries.lean), with the case $m=1$
  `COMB.isBigO_log_factorial_sub_stirling`.

* **16.6. Partitions.** `COMB.isEquivalent_card_partition` in
  [HardyRamanujan.lean](COMB/Asymptotics/HardyRamanujan.lean), from the files in
  [HardyRamanujan](COMB/Asymptotics/HardyRamanujan).

## Library layout

* [Asymptotics](COMB/Asymptotics): Pringsheim's theorem, meromorphic coefficient asymptotics,
  singularity analysis and transfer, tree functions, the Stirling series and Hardy–Ramanujan.
* [Bell](COMB/Bell): Bell numbers, partial and complete Bell polynomials, Faà di Bruno, cumulants.
* [Bernoulli](COMB/Bernoulli): Bernoulli numbers through Stirling numbers, higher-order
  Bernoulli polynomials.
* [Catalan](COMB/Catalan): Catalan families, ballot and Narayana numbers, Fuss–Catalan numbers,
  plane, labelled and unlabelled trees.
* [DFinite](COMB/DFinite): Hadamard products, diagonals, rational, algebraic and D-finite series.
* [Euler](COMB/Euler): Euler numbers and polynomials, alternating permutations, Dirichlet beta.
* [FiniteDifferences](COMB/FiniteDifferences): Newton's formula, integer-valued polynomials.
* [FormalSeries](COMB/FormalSeries): powers and roots, differential equations, inverse and
  implicit function theorems.
* [GeneratingFunctions](COMB/GeneratingFunctions): rational generating functions, inversion,
  Möbius functions, the exponential formula, labelled and unlabelled classes.
* [Hypergeometric](COMB/Hypergeometric): Chu–Vandermonde and Gauss, Pfaff–Saalschütz, Gosper,
  Zeilberger, Wilf–Zeilberger.
* [LagrangeInversion](COMB/LagrangeInversion): Lagrange inversion in one and several variables,
  the cycle lemma.
* [Lah](COMB/Lah): Lah numbers and the rising–falling factorial connection.
* [Partitions](COMB/Partitions): $q$-series, Gaussian binomials, Jacobi triple product,
  Rogers–Ramanujan, divisor sums, self-conjugate partitions, Durfee squares.
* [RiordanArray](COMB/RiordanArray): Riordan arrays and group, A- and Z-sequences, exponential
  Riordan arrays and the Sheffer correspondence.
* [Stirling](COMB/Stirling): Stirling numbers, their counting meaning, generating functions,
  Eulerian numbers.
* [UmbralCalculus](COMB/UmbralCalculus): shift-invariant and delta operators, basic, binomial-type,
  Sheffer and Appell sequences, connection constants, Abel identities, umbral composition.
