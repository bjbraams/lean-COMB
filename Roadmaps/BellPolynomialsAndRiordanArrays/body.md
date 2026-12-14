Roadmap: BellPolynomialsAndRiordanArrays (Combinatorics: Bell Polynomials and Riordan Arrays)
This PR adds the roadmap `BellPolynomialsAndRiordanArrays`. Mathlib has formal power series with substitution and compositional inverses, semidirect products, set partitions and `Multiset.bell`. Tau Ceti has the composition group of formal coordinates. Neither has Riordan arrays, Bell polynomials, a formal Faà di Bruno formula or higher cumulants. The roadmap defines the Riordan array `(d, h)` with entries `[tⁿ] d hᵏ` over a commutative ring and proves the fundamental theorem and the product law. It builds the Riordan group as the semidirect product `R⟦X⟧ˣ ⋊ (FormalCoordinate R)ᵐᵒᵖ`, with its inverse, faithful matrix representation and truncations, and the Appell and Lagrange subgroups. It proves the `A`-sequence `A = t/h̄`, Rogers' characterization and the `Z`-sequence. It defines the partial Bell polynomials as sums over set partitions and proves the count of partitions with given block sizes by `Multiset.bell`, the multinomial formula, homogeneity, weight, scaling, the recurrence, and the binomial convolution of the complete Bell polynomials. Over every commutative ring it proves `n! [tⁿ] gᵏ = k! B_{n,k}(g)`, the Faà di Bruno formula and the multiplicativity of Bell matrices. Over a `ℚ`-algebra it proves the inverse moment–cumulant formula as an equivalence. Finally it defines exponential Riordan arrays with the exponential representation of the group, and states the Pascal array, the Stirling arrays of both kinds and the Bell matrix `[1, g]`.

The README is the roadmap; `Suggested.lean` gives suggested forms of the headlines that carry a Lean name and is not an exhaustive checklist.

**Organization and sources.** The organization follows the subject, not one text. Six layers: (1) Riordan arrays; (2) the Riordan group; (3) `A`- and `Z`-sequences; (4) partial and complete Bell polynomials; (5) Faà di Bruno, Bell matrices and cumulants; (6) exponential Riordan arrays. Sources:
- Shapiro, Sprugnoli, Barry, Cheon, He, Merlini and Wang, *The Riordan Group and Applications* (Springer, 2022), Ch. 3, 4 and 6;
- Comtet, *Advanced Combinatorics* (revised and enlarged edition, Reidel, 1974), §§3.3, 3.4 and 3.7;
- Charalambides, *Enumerative Combinatorics* (CRC, 2002), Ch. 11;
- Pitman, *Combinatorial Stochastic Processes* (LNM 1875, 2006), Ch. 1.

Every headline that restates a source cites a theorem, definition, example or equation number with its printed page. I checked each locator against the printed pages (about 60 uses).

**Owned.** 70 Lean-named theorems in `Suggested.lean`:
- 30 open targets, admitted (30 `sorry` declarations). The module docstring names the 24 headline theorems among them; the other 6 are API of the definitions that is not one step from them.
- 37 proved API lemmas that do not depend on `sorry`, each by `rfl`, a structure field or a few lines from the definitions; they are sanity statements of the definitions, not targets: `riordanArray_eq_zero_of_lt` and `riordanArray_zero_right`; the components, product law, identity, `h_inv` and `d_inv_mul_subst` of `RiordanGroup`; `RiordanGroup.toMatrix_one`; the membership and component lemmas of the Appell and Lagrange subgroups, `toMatrix_inl`, `lagrangeHom_injective` and `range_lagrangeHom`; `partialBell_zero_zero`, `partialBell_succ_zero`, `partialBell_eq_zero_of_lt`, `partialBell_one_right`, `partialBell_self` and `map_partialBell`; `isHomogeneous_partialBell`, `isWeightedHomogeneous_partialBell` and `eval_partialBell_mul_pow`; `eval_completeBell`; `factorial_mul_expRiordanArray` and `factorial_smul_egf_expRiordanArray`; `RiordanGroup.toExpMatrix_one`.
- 3 proved corollaries with complete proofs from admitted targets: `RiordanGroup.toMatrix_mul` and `RiordanGroup.submatrix_toMatrix_mul` from the product theorem of 1.2, and `RiordanGroup.toExpMatrix_mul` from that of 6.2.

There are 15 owned definitions: `riordanArray`, `riordanAction`, `RiordanGroup`, `RiordanGroup.d`, `RiordanGroup.h`, `RiordanGroup.mk`, `RiordanGroup.toMatrix`, `RiordanGroup.appellSubgroup`, `RiordanGroup.lagrangeSubgroup`, `RiordanGroup.lagrangeHom`, `RiordanGroup.aSeries`, `MvPolynomial.partialBell`, `MvPolynomial.completeBell`, `expRiordanArray` and `RiordanGroup.toExpMatrix`. There are also 2 verbatim local copies (`egf`, `blockProductSum`). Every result that the Summary lists as proved has a Lean statement; the README lists its prose targets with their routes, and the module docstring lists them too, one clause each.

**Suppliers.**

On main:
- [ExponentialFormulaAndLabelledStructures](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/ExponentialFormulaAndLabelledStructures):
  - 1.1: `egf` and `blockProductSum`, copied verbatim, and the exponential formula, used in 4.4, 4.5, 5.3 and 6.1 (in 5.3 for the forward formula, a prose corollary, and the copied `egf`; in 6.1 for the copied `egf`);
  - 1.2, named in 4.5 as the multiplied form of the complete Bell recurrence;
  - 2.1, the count of partitions into `k` blocks, for a prose special value of 5.4;
  - 2.2, the exponential generating function of `S(n, k)`, for the Stirling array `[1, eᵗ − 1]` of 6.4.
- [SpecialFunctionsOrthogonalPolynomialsGeneral](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/SpecialFunctionsOrthogonalPolynomialsGeneral) 10.3 (Sheffer sequences and delta operators) borders 6.2. Its Sheffer sequences are defined by the generating function `f(t) exp(x u(t))`. For `g(0) = 1`, `f(0) = 0` and `f'(0) = 1`, the row polynomials of `[g, f]` are Sheffer in that sense, and the README says so in *Scope*. It restates neither 10.3's definition nor its characterization.
- [MathematicalStatisticsHigherOrderAndResampling](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/MathematicalStatisticsHigherOrderAndResampling) 4.1 (cumulants of laws on `ℝ`) and [FreeProbability](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/FreeProbability) (free cumulants) are named in *Scope* as nearby and not consumed.

Mathlib and Tau Ceti:
- Mathlib at 1b1ccf4:
  - substitution and `PowerSeries.substInvOfIsUnit` with `coeff_one_substInvOfIsUnit`, also for the backward direction of Rogers' theorem 3.2;
  - `PowerSeries.exp`, `PowerSeries.log` and `PowerSeries.logOf`;
  - `Nat.stirlingSecond` and `Nat.stirlingFirst`, for the Stirling arrays of 6.4;
  - `SemidirectProduct`;
  - `Finpartition`, `Nat.Partition`, `Multiset.bell` and `Multiset.bell_eq`;
  - homogeneous and weighted homogeneous `MvPolynomial`;
  - `Matrix.submatrix`.
- Tau Ceti at 2fd255d:
  - `TauCeti.FormalCoordinate` with `substAlgEquiv`, `substAlgEquiv_mul`, `substAlgEquivHom`, `subst_subst`, `toPowerSeries_mul` and `toPowerSeries_inv` (`TauCeti/RingTheory/PowerSeries/Coordinate/Basic.lean`), for Layer 2;
  - `PowerSeries.eq_subst_substInvOfIsUnit_of_subst_eq` (`TauCeti/RingTheory/PowerSeries/SubstInv.lean`), for 3.1;
  - `PowerSeries.subst_exp_logOf` and `PowerSeries.logOf_subst_exp` (`TauCeti/RingTheory/PowerSeries/Log.lean`), for 5.3;
  - `TauCeti/Order/Partition/Finpartition.lean` (pullback of a finite partition along a map), named by path as a route tool for the relabelling of 4.1 and not imported.

Open PRs:
- FormalLagrangeInversion (#4333):
  - 4.1, the solution operator of `f = t φ(f)`, named only in a remark of 3.1 (Rogers' theorem 3.2 is routed through Mathlib's `PowerSeries.substInvOfIsUnit` and does not use it);
  - 4.3, Lagrange inversion with its power corollary, named only in the remark of 3.1 that reads it as the entries of Lagrange arrays (not a target here);
  - 7.2, the tree function, for a prose special value in 5.4.
- StirlingLahAndBellNumbers (#4336):
  - 4.2, the exponential generating functions of the first kind, for the Stirling array `[1, log(1/(1 − t))]` of 6.4 and prose targets of 5.4 and 6.4;
  - 1.1, signed Stirling numbers, 1.4, orthogonality, 6.1, Lah numbers, and 6.4, the exponential generating function of the Lah numbers, used only in the prose targets of 5.4 and 6.4.
- MobiusFunctionsOfLattices (#3906, checked at head ffbd870): 4.1, the Möbius function of the partition lattice, for the Möbius-form prose corollary of 5.3.

Consumers and neighbours among the open PRs: FiniteOperatorCalculus (#4385) consumes 1.1, 2.1, 2.3 and 6.1–6.4 and carries verbatim copies of `riordanAction`, `RiordanGroup`, `RiordanGroup.d`, `RiordanGroup.h`, the two subgroups and `expRiordanArray`. SymbolicMethodAndCombinatorialClasses (#4335) names 4.1 and 5.1 under its nearby owners, for its compositional formula 4.5, and the README's *Scope* names that section in return. Neither is a dependency of this PR.

- depends on: #3906
- depends on: #4333
- depends on: #4336

**Compile.** `Suggested.lean` compiles at Mathlib `1b1ccf4` and Tau Ceti `2fd255d`, with `autoImplicit false`. The only warnings are for `sorry`, in 30 declarations; the 37 proved API lemmas compile without `sorry` (`#print axioms` shows no `sorryAx`), and the 3 proved corollaries depend on `sorry` only through the admitted product theorems. It imports `Mathlib` and three Tau Ceti modules, all at the pinned commit: `TauCeti.RingTheory.PowerSeries.Coordinate.Basic`, `TauCeti.RingTheory.PowerSeries.Log` and `TauCeti.RingTheory.PowerSeries.SubstInv`.

**Ownership.** No roadmap on main or open PR, and neither Mathlib nor Tau Ceti (at the pin or on origin/main 9704c2d), states Riordan arrays, the Riordan group, partial or complete Bell polynomials, a formal Faà di Bruno formula or the formal moment–cumulant equivalence. I searched the pinned Tau Ceti, the pinned Mathlib and the READMEs on main by content for each owned definition and Lean-named target (Bell polynomials, sums over `Finpartition` of products over the parts, block sizes, `Multiset.bell`, Stirling and Lah numbers, cumulants, Sheffer and Appell sequences, the composition group and its action on units, coefficients of powers and composites). The nearest objects are the free cumulants over noncrossing partitions of FreeProbability, the Sheffer sequences of SpecialFunctionsOrthogonalPolynomialsGeneral 10.3, the homomorphism `TauCeti.FormalCoordinate.substAlgEquivHom`, of which `riordanAction` is the restriction to units, and the exponential formula of ExponentialFormulaAndLabelledStructures 1.1, whose first conclusion is the powers theorem of 4.4 over a `ℚ`-algebra (the README owns only its extension to every commutative ring). Mathlib's `Multiset.bell` has the count of 4.2 as an open TODO in its file. Mathlib and Tau Ceti have the analytic Faà di Bruno formula, for iterated derivatives over ordered partitions; *Scope* names it as nearby. FormalLagrangeInversion's downstream list names this roadmap for the `A`-sequence and the Lagrange subgroup. StirlingLahAndBellNumbers' downstream list names this roadmap for the special values of 5.4 and the arrays of 6.4, and it consumes nothing from here.

**Related Tau Ceti work after the pin** (origin/main 9704c2d; the README does not rest on any of it):
- `TauCeti/RingTheory/PowerSeries/Subst/Inv.lean`: `PowerSeries.subst_eq_iff_eq_subst_substInvOfIsUnit`, the iff form of the pinned `PowerSeries.eq_subst_substInvOfIsUnit_of_subst_eq`. The draft was written against this iff; the README routes 3.1 through the pinned one-directional lemma, which is all the uniqueness argument needs. `TauCeti/RingTheory/PowerSeries/SubstInv.lean` no longer exists on origin/main.
- `TauCeti/Combinatorics/Enumerative/Lah.lean`: `Nat.lah` and its recurrences and closed form. These border the Lah array of 6.4 through StirlingLahAndBellNumbers 6.1.

**Prior formalization.** My project [lean-COMB](https://github.com/bjbraams/lean-COMB) (Apache 2.0), at commit 8341dcc, proves without `sorry` most of this roadmap in other forms:
- `COMB/RiordanArray/` (Basic, ASequence, Exponential, Sheffer);
- `COMB/Bell/` (Polynomial, FaaDiBruno).

The README cites it as a source, not as the specification, and lists what it lacks.

**Related work.** Mathlib PR #39498 (umbral operators via generating functions, on `R[X]` over a `ℚ`-algebra; closed without merging) is related work on the side of the finite operator calculus; FiniteOperatorCalculus (#4385) consumes Layer 6. Nothing in the roadmap uses it.

**Review and AI assistance.** :robot: I chose the scope and the sources, and I reviewed the roadmap. Claude Opus 5.5 (Claude Code):
- surveyed Mathlib, Tau Ceti, lean-COMB and the neighbouring roadmaps and open PRs;
- located the source results in local copies of the cited texts and checked the locators against the printed pages;
- drafted the README and `Suggested.lean`;
- checked each statement at small cases (`n = 0, 1`, `k = 0`, `h(0) ≠ 0`, `f(0) ≠ 0`, `g(0) ≠ 0`, the empty partition);
- recomputed every number in the Checks with a script (exact rationals and sympy, brute force over set partitions, and checks over `ℤ`).

Compilation checks that the interfaces elaborate; it does not establish the admitted targets.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
