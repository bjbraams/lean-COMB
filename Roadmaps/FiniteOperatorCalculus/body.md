Roadmap: FiniteOperatorCalculus (Combinatorics: The Finite Operator Calculus)
This PR adds the roadmap `FiniteOperatorCalculus`, the finite operator calculus of Rota, Kahaner and Odlyzko. Mathlib has `Polynomial.taylor`, the derivative, the Pochhammer polynomials, and power series with substitution and compositional inverses. Tau Ceti has the Taylor exponential of a derivation and the group of formal coordinates. Neither has shift-invariant operators, delta operators, basic sequences, binomial type, Sheffer sequences for a delta operator, the Pincherle derivative or umbral composition. Over a commutative `ℚ`-algebra `A` the roadmap proves that `f ↦ f(D)` is an algebra isomorphism from `A⟦t⟧` onto the operators on `A[x]` that commute with every shift, with the indicator as inverse. It characterizes delta operators as the `f(D)` with `f(0) = 0` and `f′(0)` a unit, proves existence and uniqueness of basic sequences with generating function `e^{x f̄(t)}`, and the equivalence with binomial type. It treats the forward and backward differences, the Touchard polynomials, Sheffer and Appell sequences with the Sheffer identity, the first expansion theorem, the Pincherle derivative, the transfer formulas, the Abel polynomials with Abel's identity over every commutative ring, and umbral composition, which on Sheffer sequences is the product of the exponential Riordan group.

The README is the roadmap; `Suggested.lean` states the headlines: the statements that carry a Lean name, among them every result of the README's Summary. Its module docstring names the headline theorems and lists which declarations are targets, which are proved API and which are derived corollaries. The corollaries that the README states in prose are targets of the README.

**Organization and sources.** The organization follows the subject, not one text. Six layers: (1) the action of power series and the isomorphism theorem; (2) the polynomials of `g(t) e^{x φ(t)}`; (3) delta operators, basic sequences and binomial type; (4) Sheffer and Appell sequences; (5) expansion, Pincherle derivative, transfer formulas and Abel polynomials; (6) umbral composition, the Sheffer group and connection constants. Sources:
- Rota, Kahaner and Odlyzko, *Finite operator calculus*, J. Math. Anal. Appl. 42 (1973), 684–760;
- Roman, *The Umbral Calculus* (Academic Press, 1984), Ch. 2–5;
- Kung, Rota and Yan, *Combinatorics: The Rota Way* (Cambridge, 2009), Ch. 4;
- Shapiro et al., *The Riordan Group and Applications* (Springer, 2022), Ch. 6;
- Comtet, *Advanced Combinatorics* (Reidel, 1974), §3.1.

Every statement that restates a source cites a theorem, section or equation number with its printed page. I checked each locator against the printed pages; the README's References say which edition the page numbers follow (the journal for Rota–Kahaner–Odlyzko, Academic Press 1984 for Roman, Cambridge 2009 for Kung–Rota–Yan, Springer 2022 for Shapiro et al., the revised and enlarged Reidel edition of 1974 for Comtet). Layers 3–6 are proved through the generating function `g(t) e^{x φ(t)}` and the operator rule of 2.3, where the sources argue with operators, the binomial identity and the first expansion theorem. Nine routes therefore differ from proofs in the cited sources; the README lists them in *Conventions* and says so at each route: the representation theorem (1.3, proved before the expansion theorem), kernel and degree of a delta operator (3.1), existence, uniqueness and generating function of basic sequences (3.2), the converse of binomial type (3.3), the Sheffer identity (4.1), the first expansion theorem (5.1), the first transfer formula (5.3, through Lagrange inversion), the composition law (6.2, the product of exponential Riordan arrays, the route of Shapiro et al.) and the two identities of the Abel polynomials (5.4, from binomial type and the Sheffer identity as in Kung–Rota–Yan and Roman, where Comtet and Rota–Kahaner–Odlyzko use the expansion theorem).

**Owned.** 54 Lean-named theorems in `Suggested.lean`:
- 32 open targets, admitted (32 `sorry` declarations). None of them closes by `rfl`, `simp`, `simp` with the definitions unfolded, `ext` followed by `simp`, `decide`, `omega`, `ring`, `tauto`, `aesop` or `exact?`, nor by `simp` with the earlier targets as simp lemmas;
- 10 proved API lemmas, proved from Mathlib and not depending on `sorry`; they are sanity statements of the definitions, not targets (`natDegree_derivativeAction_le`, `eval_zero_derivativeAction_X_pow`, `mem_shiftInvariant`, `eq_zero_of_eval_natCast_eq_zero`, `mk_shefferPoly`, `shefferPoly_one_X`, `shefferPoly_X_mul`, `umbralLinearMap_monomial`, `umbralComp_assoc`, `RiordanGroup.toSheffer_one`);
- 12 derived corollaries, each derived in the file in a few lines from Lean-named targets (`taylor_mem_shiftInvariant`, `indicator_derivativeActionₗ`, `derivativeActionₗ_injective`, `exists_algEquiv_shiftInvariant`, `isSheffer_iff_eq_shefferPoly`, `IsDeltaOperator.existsUnique_isBasicSequence`, `isShefferSequence_derivativeActionₗ_iff`, `pincherleDeriv_derivativeActionₗ`, `IsDeltaOperator.isUnit_pincherleDeriv`, `IsBasicSequence.succ_eq_X_mul`, `RiordanGroup.toSheffer_mul`, `RiordanGroup.toSheffer_injective`). They carry no `sorry` of their own and depend on `sorry` through the admitted targets they are derived from (`#print axioms` shows `sorryAx` for each); each is a theorem once those targets are proved. The isomorphism theorem is among them: it is derived from the algebra map of 1.1, the representation theorem and the agreement of the linear map with `derivativeAction`, which stay targets.

There are 15 owned definitions, of which `IsDeltaOperator`, `IsBasicSequence`, `IsBinomialType`, `IsAppell`, `pincherleDeriv`, `abelPolynomial`, `umbralLinearMap`, `umbralComp`, `derivativeActionₗ` and `shiftInvariant` are declared over a commutative ring and `touchard` over a commutative semiring: `derivativeActionₗ`, `shiftInvariant`, `indicator`, `shefferPoly`, `IsDeltaOperator`, `IsBasicSequence`, `IsBinomialType`, `touchard`, `IsShefferSequence`, `IsAppell`, `pincherleDeriv`, `abelPolynomial`, `umbralLinearMap`, `umbralComp` and `RiordanGroup.toSheffer`. There are also 9 verbatim local copies (`derivativeAction`, `IsSheffer`; `riordanAction`, `RiordanGroup`, `RiordanGroup.d`, `RiordanGroup.h`, `RiordanGroup.appellSubgroup`, `RiordanGroup.lagrangeSubgroup`, `expRiordanArray`). The README lists its prose targets with their routes, and the module docstring lists them too, one clause each.

**Suppliers.**

On main:
- [SpecialFunctionsOrthogonalPolynomialsGeneral](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/SpecialFunctionsOrthogonalPolynomialsGeneral):
  - 10.1, the difference relations of the falling and rising factorials, for the lowering relations of 3.4;
  - 10.3, `derivativeAction` and `IsSheffer` (copied verbatim), the lowering criterion (4.1, 4.2, 5.4) and the Sheffer property of the Bernoulli and Hermite polynomials (4.2, prose). The README's *Scope* says what 10.3 states about translations and delta operators and what Layers 1 and 3 add.
- [SpecialFunctionsGamma](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/SpecialFunctionsGamma) 4.3 (Lah expansion over `ℂ`) and [ClassicalArithmeticCompletion](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/ClassicalArithmeticCompletion) 3.38 (Gregory–Newton) are named as owners of neighbouring statements and not consumed.
- [ExponentialFormulaAndLabelledStructures](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/ExponentialFormulaAndLabelledStructures) 2.2 (the exponential generating function of `S(n, k)`) is named in *Scope* as the statement on which the Stirling array of BellPolynomialsAndRiordanArrays 6.4 rests. Nothing is consumed from it directly.

Mathlib and Tau Ceti:
- Mathlib at 1b1ccf4:
  - `Polynomial.taylor`, the derivative, `Polynomial.lsum`, `Subalgebra.centralizer`;
  - `Polynomial.fwdDiff_iter_degree_eq_factorial` and `fwdDiff_iter_eq_sum_shift`, for the proved vanishing lemma of 1.3;
  - the Pochhammer polynomials and `Nat.stirlingSecond`;
  - `PowerSeries.subst`, `PowerSeries.substInvOfIsUnit`, `PowerSeries.exp`, `PowerSeries.log`, `PowerSeries.derivative`;
  - `Polynomial.bernoulli`, `Polynomial.hermite`, `MvPolynomial.map_injective`.
- Tau Ceti at 2fd255d:
  - `Polynomial.taylorExp_smul_derivative'` and `Derivation.taylorExp_apply_eq_sum` (`TauCeti/RingTheory/Derivation/TaylorExp.lean`), for Boole's formula in 1.2;
  - `TauCeti.descPochhammer_natDegree` (`TauCeti/RingTheory/Polynomial/Pochhammer.lean`), for 3.4;
  - `TauCeti.FormalCoordinate` (`TauCeti/RingTheory/PowerSeries/Coordinate/Basic.lean`), under the copied `RiordanGroup`.

Open PRs:
- BellPolynomialsAndRiordanArrays (#4358):
  - 1.1, triangularity and diagonal of Riordan arrays, for the degree of 2.2;
  - 2.1, the Riordan group and its product law (copied definitions), for 6.3;
  - 2.3, the Appell and Lagrange subgroups (copied definitions), for 6.4;
  - 6.1, `expRiordanArray` (copied);
  - 6.2, the fundamental theorem with its row-polynomial corollary, consumed as the coefficient statement of 2.2, and the product of exponential arrays, for 6.2;
  - 6.3, the exponential matrix of a group element, whose row polynomials are the Sheffer sequence of 6.3; its faithfulness is a second route to the injectivity of 6.3, which `Suggested.lean` derives from 2.2 and 2.3;
  - 6.4, the Stirling array `[1, eᵗ − 1]` (stated in Lean there), for the Touchard polynomials of 3.4, and the three arrays `[1, eᵗ − 1]`, `[1, log(1 + t)]` and `[1, t/(1 − t)]` (the last two targets in prose there) for the instances named in 6.5.
- FormalLagrangeInversion (#4333):
  - 4.1 and 4.3, the solution of `w = t φ(w)` and Lagrange inversion with its power corollary, for the transfer formulas 5.3;
  - 7.2, the tree function, for a prose corollary of 5.4.

No roadmap on main and no open PR consumes this one. EulerAndNorlundPolynomials (#4359) is a neighbour that the README does not name: its Euler polynomials and its Bernoulli and Euler polynomials of general order are Appell sequences (its 1.2, 5.2 and 6.2 state the derivative relations and addition formulas directly), instances of 4.2 here; neither roadmap consumes the other.

- depends on: #4333
- depends on: #4358

**Compile.** `Suggested.lean` compiles at Mathlib `1b1ccf4` and Tau Ceti `2fd255d`, with `autoImplicit false`. The only warnings are for `sorry`, in 32 declarations; the 10 proved API lemmas compile without `sorry` (`#print axioms` shows no `sorryAx`), and the 12 derived corollaries have complete derivations from the admitted targets and show `sorryAx` only through them. It begins with `import Mathlib` and imports three Tau Ceti modules, all at the pinned commit: `TauCeti.RingTheory.PowerSeries.Coordinate.Basic`, which the copied `RiordanGroup` uses, and `TauCeti.RingTheory.Derivation.TaylorExp` and `TauCeti.RingTheory.Polynomial.Pochhammer`, whose declarations are route suppliers of 1.2 and 3.4 (README, *From Tau Ceti*) and occur in the file by `#check`. Each layer ends with the `#check` lines of the supplier declarations that the README names in that layer and that no declaration of the file uses.

**Ownership.** No roadmap on main or open PR, and neither Mathlib nor Tau Ceti (at the pin or on origin/main 92cc747), states shift-invariant operators as an algebra, the isomorphism theorem, delta operators and basic sequences in general, binomial type, the Pincherle derivative, the transfer formulas, the Abel polynomials or umbral composition. BellPolynomialsAndRiordanArrays owns the exponential Riordan arrays and their row-polynomial corollary and leaves the Sheffer correspondence, umbral composition and binomial type to this roadmap. ExponentialFormulaAndLabelledStructures, on main, names polynomials of binomial type as outside its scope. Nothing is consumed from it directly; BellPolynomialsAndRiordanArrays 6.4, which 3.4 consumes for the Touchard coefficients, states its Stirling array of the second kind in Lean, with a route through ExponentialFormulaAndLabelledStructures 2.2. I searched the pinned Tau Ceti, Mathlib at the pin and the READMEs on main by content for every owned definition and Lean-named target (shift- and translation-invariant operators on polynomials, operators commuting with `Polynomial.taylor` or with the derivative, delta operators, basic sequences, binomial type, Sheffer and Appell sequences, umbral composition, the Pincherle derivative, Abel polynomials, Touchard polynomials, connection constants, a coproduct on `R[X]`). The hits are the suppliers already listed: SpecialFunctionsOrthogonalPolynomialsGeneral 10.1 and 10.3 on main, and in Tau Ceti the Taylor exponential and the degree of the falling factorial. Tau Ceti also has the Hopf algebra of the additive group, on `SymmetricAlgebra R M` (`TauCeti/Algebra/HopfAlgebra/SymmetricAlgebra/Basic.lean`), not on `R[X]`; the roadmap states binomial type by values at points and uses no coproduct, and the README says so.

**Related Tau Ceti work after the pin** (origin/main 92cc747; the README does not rest on any of it):
- `TauCeti/Algebra/Group/ForwardDiff.lean`: `Polynomial.eq_zero_of_eval_natCast_eq_zero`, the vanishing lemma that `Suggested.lean` proves locally as `eq_zero_of_eval_natCast_eq_zero` from pinned Mathlib; and `TauCeti.fwdDiff_iter_pow_apply_zero` (`Δᵏ tⁿ` at `0` is `k! S(n, k)`), which the draft used for the Touchard coefficients, now routed through BellPolynomialsAndRiordanArrays 6.4.
- `TauCeti/RingTheory/Polynomial/Pochhammer.lean`: `TauCeti.fwdDiff_descPochhammer_succ_eval`, `TauCeti.bwdDiff_ascPochhammer_succ_eval`, `TauCeti.bwdDiff_iter_ascPochhammer_eval` and `TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval`, with `bwdDiff` in `TauCeti/Algebra/Group/BackwardDiff.lean`. They are the pointwise difference relations that 3.4 consumes from SpecialFunctionsOrthogonalPolynomialsGeneral 10.1, and the Stirling expansion named in 6.5.
- `TauCeti/RingTheory/Polynomial/Hermite/Heat.lean`: `hermiteHeat` with the addition formula `eval_hermiteHeat_add_add`, a binomial-type identity in the pair (point, variance) for the Hermite polynomials with a variance parameter; it is not an instance of `IsBinomialType`, which has one sequence.
- Nothing after the pin concerns Sheffer sequences, delta operators of the finite operator calculus, umbral composition or Abel polynomials.

**Prior formalization.** My project [lean-COMB](https://github.com/bjbraams/lean-COMB) (Apache 2.0), at commit 8341dcc, proves without `sorry` most of this roadmap in other forms:
- `COMB/UmbralCalculus/` (ShiftInvariant, BasicSequence, RowPolynomial, BinomialType, Expansion, Sheffer, Composition, Connection, Abel);
- `COMB/RiordanArray/Sheffer.lean`.

The README cites it as a source, not as the specification, and lists what it lacks.

**Related roadmaps.** StirlingLahAndBellNumbers (#4336) is named in 6.5 and in *Scope* as the owner of the Stirling and Lah expansions (its 1.2, 1.3 and 6.3) and of the inverse relations (its 1.4 and 6.3), which are instances of 6.5 and are not targets here. No route rests on it and nothing is copied from it, so it is not a dependency.

**Related work.** Mathlib PRs leanprover-community/mathlib4#39410 (Hopf algebra structure on polynomials), leanprover-community/mathlib4#39465 (delta operators and Rota's classification) and leanprover-community/mathlib4#39498 (umbral operators via generating functions), each built on the one before and all closed without merging, cover parts of Layers 3 and 6. The README names them by title. Nothing in the roadmap uses them.

**Review and AI assistance.** :robot: I chose the scope and the sources, and I reviewed the roadmap. Claude Opus 5.5 (Claude Code):
- surveyed Mathlib, Tau Ceti, lean-COMB and the neighbouring roadmaps and open PRs;
- located the source results in local copies of the cited texts and checked the locators against the printed pages;
- drafted the README and `Suggested.lean`;
- checked each statement at small cases (`n = 0, 1`, the zero ring, `ℚ × ℚ`, constants, `φ′(0) = 0`, `s₀ = 0`, `z = 0`);
- tried the one-tactic closers on every admitted statement and proved in the file what closes in a few lines;
- recomputed every number in the Checks with a script (exact arithmetic with sympy).

Compilation checks that the interfaces elaborate; it does not establish the admitted targets.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
