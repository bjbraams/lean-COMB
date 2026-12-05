# Credits

The declarations in [COMB](COMB.lean) formalize statements selected in [GAPS.md](GAPS.md). The
mathematical sources are listed in [COMB-bib.md](COMB-bib.md) and cited in the module docstrings.

The Lean development uses Mathlib and the TauCeti revision pinned in
[lake-manifest.json](lake-manifest.json). The TauCeti declarations it reuses are listed below.

- Lagrange inversion uses TauCeti's substitution into Laurent series
  `TauCeti.LaurentSeries.substAlgHom`, with its chain rule `derivative_substAlgHom` and the
  invariance of the residue `coeff_neg_one_substAlgHom_mul_derivative`. The Piola identity uses
  Jacobi's formula `Derivation.leibniz_det`, and the multivariate existence proof uses
  `MvPowerSeries.coeff_subst_sub_subst_of_degree_le`.
  [Basic.lean](COMB/LagrangeInversion/Basic.lean)
  [Piola.lean](COMB/LagrangeInversion/Piola.lean)
  [MultivariateExistence.lean](COMB/LagrangeInversion/MultivariateExistence.lean)
  [SubstCoeff.lean](COMB/FormalSeries/SubstCoeff.lean)
  [InverseFunction.lean](COMB/FormalSeries/InverseFunction.lean)
- Powers and logarithms of formal series use TauCeti's results on Mathlib's `PowerSeries.logOf`:
  `subst_exp_logOf`, `logOf_subst_exp`, `logOf_inj`, `logOf_mul` and `constantCoeff_subst_exp`.
  [Powers.lean](COMB/FormalSeries/Powers.lean)
- The D-finite closure properties use TauCeti's `PowerSeries.IsDFinite` with
  `isDFinite_iff_exists_smul_iterate_mem_span`, `isDFinite_polynomial` and
  `PowerSeries.isDFinite_iff_pRecursive`, and the torsion lemma
  `Submodule.exists_smul_mem_of_forall_exists_smul_mem`. The Hadamard product with a rational
  series uses `PowerSeries.coeff_iterate_derivative_eq_descFactorial`, and the diagonal theorem
  uses the exchange of variables `PowerSeries.swap`.
  [Closure.lean](COMB/DFinite/Closure.lean)
  [Algebraic.lean](COMB/DFinite/Algebraic.lean)
  [RationalHadamard.lean](COMB/DFinite/RationalHadamard.lean)
  [IteratedPowerSeries.lean](COMB/DFinite/IteratedPowerSeries.lean)
- Möbius inversion on set partitions uses TauCeti's incidence-algebra identity
  `IncidenceAlgebra.sum_Iic_sum_Iic_mu_mul` and its `Finpartition` lemmas `bind_le`,
  `restrict_bind`, `bind_restrict`, `prod_parts_bind`, `eq_bot_iff_forall_card_eq_one` and
  `parts_top`. [Mobius.lean](COMB/GeneratingFunctions/Mobius.lean)
- Rational generating functions use TauCeti's closed form of linear recurrences
  `LinearRecurrence.isSolution_iff_exists_eq_sum_eval_mul_pow`.
  [Rational.lean](COMB/GeneratingFunctions/Rational.lean)
- Unlabelled structures use TauCeti's logarithm lemmas `logOf_mul`, `logOf_prod`, `logOf_inj`,
  `logOf_subst_exp` and `logOf_one_sub_C_mul_X`, and `PowerSeries.subst_one`.
  [Unlabelled.lean](COMB/GeneratingFunctions/Unlabelled.lean)
- The Stirling series uses TauCeti's Euler–Maclaurin formula
  `TauCeti.sum_Icc_eq_eulerMaclaurin_of_hasDerivAt`.
  [StirlingSeries.lean](COMB/Asymptotics/StirlingSeries.lean)
- Newton series and integer-valued polynomials use TauCeti's binomial polynomial basis
  `span_binomialPolynomialBasis_image_Iic_eq_degreeLE`, `ringChooseSpan`, `Ring.choose_intCast`
  and `moduleNNRat`.
  [Newton.lean](COMB/FiniteDifferences/Newton.lean)
  [IntegerValued.lean](COMB/FiniteDifferences/IntegerValued.lean)
- Chu–Vandermonde and Pfaff–Saalschütz use TauCeti's Chu–Vandermonde identity
  `sum_neg_one_pow_mul_choose_ascPochhammer`, the rising-factorial lemmas
  `ascPochhammer_add_eval`, `ascPochhammer_eval_neg_natCast` and
  `ascPochhammer_eval_neg_sub_add_one`, and `ordinaryHypergeometricCoefficient_add_one`.
  [ChuVandermonde.lean](COMB/Hypergeometric/ChuVandermonde.lean)
  [PfaffSaalschutz.lean](COMB/Hypergeometric/PfaffSaalschutz.lean)
  [ProperHypergeometric.lean](COMB/Hypergeometric/ProperHypergeometric.lean)
- Stirling numbers use TauCeti's `pow_eq_sum_stirlingSecond_mul_descPochhammer_eval` and
  `fwdDiff_iter_pow_apply_zero`. [Basic.lean](COMB/Stirling/Basic.lean)
- Euler and Bernoulli polynomials use TauCeti's `bernoulli_eval_inv_two`, and higher-order
  Bernoulli numbers use `moduleNNRat`.
  [Bernoulli.lean](COMB/Euler/Bernoulli.lean)
  [HigherOrder.lean](COMB/Bernoulli/HigherOrder.lean)
- The Riordan group uses TauCeti's group of formal coordinates `FormalCoordinate`.
  [Basic.lean](COMB/RiordanArray/Basic.lean)
- The umbral calculus uses TauCeti's `descPochhammer_succ_eval_add_one` and the Hermite
  derivative rule `derivative_hermite_succ`.
  [BasicSequence.lean](COMB/UmbralCalculus/BasicSequence.lean)
  [Sheffer.lean](COMB/UmbralCalculus/Sheffer.lean)
- Gaussian binomial coefficients use TauCeti's `Nat.Partition.card_parts_le`.
  [GaussianBinomial.lean](COMB/Partitions/GaussianBinomial.lean)
- The Catalan families use TauCeti's hook-length formula `standardCount_mul_prod_hookLength`
  with `YoungDiagram.rect` and `hookLength`, and the ballot and Narayana statements use
  `NoncrossingPartition.card_fin_mul_card_parts_eq` and `card_fin_eq_catalan`.
  [Families.lean](COMB/Catalan/Families.lean)
  [Ballot.lean](COMB/Catalan/Ballot.lean)
