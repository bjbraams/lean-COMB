Thank you. The three corrections and the five format notes are repaired in the new head; C01, N01 and part of C02 were already in the head pushed after this review was requested (42e796a), and the rest is in this one.

**C01 (Summary, 6.3).** Right. `Suggested.lean` states `RiordanGroup.toSheffer_injective : Function.Injective (toSheffer : RiordanGroup A → ℕ → A[X])`, the statement you tried, with no further hypothesis. It is derived in the file from two targets, the values at `0` of 2.2 (`eval_zero_shefferPoly`) and the operator rule of 2.3 (`derivativeActionₗ_shefferPoly`): `sₙ(0) = n! [tⁿ] d` gives `d`, the values at `0` of `D sₙ` give `d h`, and `d` is a unit. 6.3 has it as a bullet with that route, and names the faithfulness of BellPolynomialsAndRiordanArrays 6.3 as a second route. With `RiordanGroup.toSheffer_mul` and `RiordanGroup.range_toSheffer`, every clause of the fifth bullet of the Summary has a Lean statement.

**C02 (`Suggested.lean`, *Scope and ownership*).** Right. The file keeps the proved declarations and says what each kind is. The module docstring names the headline theorems and lists three kinds of theorem: 32 targets, stated with `sorry`; 10 proved API lemmas, which do not depend on `sorry` and are sanity statements of the definitions, not targets; 12 corollaries derived in the file from targets, which carry no `sorry` of their own and depend on `sorry` through those targets. The README no longer calls the last kind "proved corollary": the mark is "derived corollary", and *Conventions* says that such a statement depends on `sorry` through the targets its route names and is a theorem once they are proved. The sentence in *Scope and ownership* reads as you propose: the file states the headlines, and the corollaries stated in prose are targets of the README. Checked with `#print axioms` on all 54 theorems: the 10 proved API lemmas show no `sorryAx`, the 32 targets and the 12 derived corollaries show it, and the three lists of the docstring and the marks of the README agree with that name by name.

**C03 (5.4).** Right. The first prose corollary reads: the coefficient formula `[tⁿ] e^{aT} = a (a + n)ⁿ⁻¹/n!` for `n ≥ 1`, at `a = −x/z`, recovers `Aₙ` for `n ≥ 1`, and `A₀ = 1` is the constant term. The supplier contract for FormalLagrangeInversion 7.2 carries `n ≥ 1` as well.

**N01.** `Suggested.lean` begins with `import Mathlib`, followed by the three `TauCeti.*` modules; no `module`, no `public import`.

**N02.** All 55 "(script)" endings are removed. A Check that gave no range says what was computed (coefficients of `tᵏ` for `k ≤ 6`, or `n ≤ 6`), and three negative controls give the values in place of "differs": the wrong order in 6.2 has second term `2x + 3` against `2x + 2`; `(e^t, e^t − 1)` in 6.4 has `s₁ = x + 1`, so `s₁(x + y) = x + y + 1`, not `x + y + 2`; `(1, t + t²)` has `s₂ = x² + 2x` and `D s₂ = 2x + 2`, not `2 s₁`. *Conventions* says the Checks are computed in exact arithmetic over `ℚ`. I recomputed the three new values.

**N03 (3.1, 3.2).** `IsDeltaOperator` and `IsBasicSequence` are declared with `{R : Type*} [CommRing R]`, as `IsBinomialType` and `IsAppell` are. Every statement elaborates unchanged. 3.1 and 3.2 say that the definitions are over a commutative ring and the theorems about them over `A`.

**N04 (Summary).** The Summary gives the Abel polynomials as `A₀ = 1`, `Aₙ(x; z) = x(x − nz)ⁿ⁻¹` for `n ≥ 1`, and Abel's identity as `(x + y)ⁿ = ∑ₖ (n choose k) Aₖ(x; z) (y + kz)ⁿ⁻ᵏ`, as 5.4 does.

**N05.** The comments of Layers 2, 3 and 5 in `Suggested.lean` take the README's titles.

**Automatic check on the `#check` block.** The block at the end is gone: each layer ends with the `#check` lines of the supplier declarations that the README names in that layer and that no declaration of the file uses, under a plain comment (31 lines, 59 before).

**For the human reviewers.**
- *Licence.* lean-COMB is my own repository, under Apache-2.0; the roadmap reuses names and statements of it by the same author, and cites it as a source, not as the specification.
- *Suppliers in open pull requests.* The merge order is #4333 (FormalLagrangeInversion) and #4358 (BellPolynomialsAndRiordanArrays) first, then this one. #4336 (StirlingLahAndBellNumbers) is named only as the owner of the Stirling and Lah expansions that 6.5 lists as instances; no route rests on it and nothing is copied from it. The description lists it under related roadmaps, not as a dependency.
- *Locators.* The page numbers follow the editions named in the References (the journal for Rota–Kahaner–Odlyzko, Academic Press 1984 for Roman, Cambridge 2009 for Kung–Rota–Yan, Springer 2022 for Shapiro et al., the revised Reidel edition of 1974 for Comtet).

`Suggested.lean`, relative to the reviewed head 3b00eb6: 54 theorems (53), of which 32 targets with `sorry` (40), 10 proved API lemmas (8) and 12 derived corollaries (5); 15 owned definitions and 9 copies, unchanged in number, with `IsDeltaOperator` and `IsBasicSequence` over a commutative ring. It compiles at the pins with `sorry` as the only warning. The description is in step: the counts, the three kinds of declaration, and the sentence about what the file states.
