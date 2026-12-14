<!-- Independent pre-review, 2026-12-06, of the draft as retargeted to Mathlib 1b1ccf4 / Tau Ceti 2fd255d -->
Pre-review (independent, adversarial) of `~/lean-COMB/Roadmaps/BellPolynomialsAndRiordanArrays/`

Verdict: CHANGES NEEDED

**Summary.** No statement is false. I recomputed every Lean-named headline at small and degenerate
cases and on random data, including Faà di Bruno, powers and Bell-matrix multiplicativity with
`f(0) ≠ 0`, the cumulant equivalence and Rogers/`Z`-sequence. All of them hold as written, and all
the numbers in the Checks are right. `Suggested.lean` compiles at the pins with exactly 67 `sorry`
warnings and nothing else. Every Shapiro, Comtet, Charalambides and Pitman locator matches its
printed page.

Changes are needed for three reasons:
- About a third of the admitted "targets" are `rfl`/one-line API.
- The Lean-named Rogers theorem is routed through an open PR when Mathlib suffices.
- The README carries a Mathlib PR number.

The local copies from #3561 (`egf`, `blockProductSum`) are verbatim at head 6386894. The section
numbers cited for #4333 (4.1, 4.3, 7.2), #4336 (1.1, 1.4, 4.2, 6.1, 6.4), #3561 (1.1, 1.2, 2.1,
2.2) and #3906 (4.1) exist with the content claimed. Their names appear only in prose.

## Findings

1. **F01** (P2) 21 of the 67 admitted declarations are `rfl`-level or one-line API, not targets

   Family lesson (ROADMAP-LESSONS, lean-COMB wave 1): "A short composition of Mathlib lemmas that the
   draft needs should be a proved lemma in `Suggested.lean`, described as proved API, not a target."
   In a scratch copy, at the pins, I replaced these `sorry`s, and the file compiles with 46 `sorry`s
   and no other warning (scratch file
   `scratch_comb/work/prereview/BellPolynomialsAndRiordanArrays/P2.lean`):
   - Proved by `rfl`: `d_mk` (183), `h_mk` (188), `h_mul` (214), `d_one` (218), `h_one` (222),
     `h_inv` (227), `d_inl` (281), `h_inl` (285), `d_lagrangeHom` (296), `h_lagrangeHom` (300).
     So `h_inv` is Tau Ceti `toPowerSeries_inv` by definition, and `h_mul` is `toPowerSeries_mul`.
   - Proved in one line:
     - `riordanArray_zero_right` (108), by `simp [riordanArray]`;
     - `isUnit_constantCoeff_d`, `constantCoeff_h`, `isUnit_coeff_one_h` (193–201), each by
       `exact` a structure field;
     - `d_mul` (210), by `simp [d, h, riordanAction]`;
     - `lagrangeHom_injective` (305), by `inr_injective.comp (MulEquiv.inv' _).injective`.
   - Proved in at most five lines: `ext` (205), `mem_appellSubgroup` (273), `mem_lagrangeSubgroup`
     (277), `range_lagrangeHom` (309) (`MonoidHom.range_comp` with `simp`) and
     `factorial_mul_expRiordanArray` (577) (`field_simp`).

   The README itself demotes "one step from Mathlib's semidirect product API" facts to prose (2.3).
   The Lean-named versions are on the same footing, so the reviewer will ask why they are open
   targets. Smallest fix:
   - Give these declarations their proofs in `Suggested.lean` under a heading such as "Proved API of
     the owned definitions".
   - Say in the README (2.1, 2.3, 6.1) and the module docstring that they are proved API.
   - Update the counts in `body.md` ("67 Lean-named theorems … 67 `sorry`") and the compile
     statement.

   `factorial_smul_egf_expRiordanArray` ("Both are the definition", README line 627) and
   `toMatrix_one` are probably in the same class, but I did not attempt them.

2. **F02** (P2) Rogers' theorem (3.2, Lean-named) is routed through the open PR
   FormalLagrangeInversion 4.1, although Mathlib suffices

   Route, README lines 308–313: "Let `h` be the solution of `h = t A(h)` from FormalLagrangeInversion
   4.1". In the backward direction `a₀` is already shown to be a unit, so `A = mk a` is a unit. Then:
   - Put `h := PowerSeries.substInvOfIsUnit (X · A⁻¹)`.
   - From `(X A⁻¹)(h) = X` (`subst_substInvOfIsUnit_*`) and `subst_mul`, `h · A⁻¹(h) = X`, so
     `h = X A(h)`.
   - `h'(0) = a₀` follows from `coeff_one_substInvOfIsUnit`.

   The wave-2 rule is "consume from open PRs only where necessary (prefer main, Mathlib, Tau Ceti at
   the pin)". With this route the only Lean-named target that depends on #4333 becomes independent
   of it. #4333 is then needed only for the prose corollaries of 3.1 and 5.4. Fix:
   - Replace the route sentence.
   - Drop FormalLagrangeInversion 4.1 from the 3.2 *Needs* line (301) and from the Layer 3
     Dependencies (343).
   - Adjust body.md ("4.1 … for 3.1 and Rogers' theorem 3.2") and the contract at line 853–854.
   - Keep the FLI 4.1 identification as a prose remark if wanted.

3. **F03** (P2) The README cites an unmerged Mathlib PR by number

   README line 914: "Mathlib PR #39498 (umbral operators and delta operators on `R[X]`) is related
   work …". The brief's form rule is no PR numbers in the README, and the owner's rule is that the
   README describes only what is at the pin. Move this sentence to body.md (for example under
   "Prior formalization" or "Related work") and delete it from the README.

## Small corrections (non-blocking)

1. **C01** The README is inconsistent about where ExponentialFormulaAndLabelledStructures 1.1 is used
   - Contract, line 841: "Used in 4.4, 4.5, 5.1, 5.3 and 6.1."
   - 5.1's *Needs* (497) does not list it, and the 5.1 route does not use it.
   - body.md says "used in the routes of 4.4, 4.5 and 5.3".

   Make all three say "4.4, 4.5, 5.3 and 6.1", where 5.3 and 6.1 use it for the copied `egf`.

2. **C02** The multiplier relating ExponentialFormulaAndLabelledStructures 1.2 to the complete Bell
   recurrence differs between two places
   - 4.5 (line 473–474): "the same recurrence multiplied by `n + 1`".
   - Scope (line 787–789): "multiplied by `n`".

   Both are right under different indexings (EF 1.2 at index `n` is the 4.5 recurrence at `n − 1`
   times `n`). Pick one. A suggestion: "multiplied by `n + 1` (EF 1.2 at index `n + 1`)".

3. **C03** The FormalLagrangeInversion 7.2 contract (line 857) drops the filed hypothesis `k ≤ n`

   Filed text: "**Powers** (`PowerSeries.natCast_mul_coeff_treeFunction_pow`): for `k ≤ n`,
   `n [Xⁿ] Tᵏ = k nⁿ⁻ᵏ/(n − k)!`". Add "for `k ≤ n`" to the contract.

4. **C04** "Bell matrix" means two different things
   - 2.3 (line 235) uses it for Shapiro's Bell subgroup `(g, tg)`.
   - Summary (42), 5.2 (512–520) and 6.4 (700) use it for Comtet/Pitman's iteration matrix
     `(B_{n,k}(g))`.

   Call the first "the Bell subgroup of Shapiro et al." (or "Bell-type Riordan arrays `(g, tg)`").
   Keep "Bell matrix `B(g)`" for the second.

5. **C05** A locator in Beyond is vague and partly wrong

   Line 875: "Total positivity of Riordan arrays, involutions in the Riordan group, and the Riordan
   group as a Lie group (Shapiro et al., …, later chapters, cited by title)". The book has nine
   chapters (TOC, pp. vii–viii). None treats total positivity or involutions in the Riordan group;
   there is only Exercise 3.7 on pseudo-involutions and the Lie-structure remark in §3.3, p. 64.
   Either cite §3.3, p. 64 for the Lie structure and drop the other two attributions, or cite a
   source that treats them.

6. **C06** Docstring locators not in the README
   - `sum_riordanArray_mul_coeff` cites "(3.1.5), p. 57" (correct, the "fundamental rule"). This is
     neither in the README bullet (line 104–106) nor in References.
   - `eq_aSeries_of_h_eq` cites "p. 71" (correct, the uniqueness remark after (4.1.2)), not in the
     README bullet (273).
   - `h_inv` adds Theorem 3.2, p. 52.

   Either add these locators to the README and References, or remove them from the docstrings.

## Format notes (non-blocking)

1. **N01** Several Checks bullets state two facts
   - 1.1 bullet 2 (`n = k = 0`; `(d, 0)`).
   - 2.1 bullet 2 (identity; `(d, t)(e, t)`).
   - 3.1 bullets 1 and 2.
   - 3.3 bullet 1 (Pascal; Catalan).
   - 4.2 bullet 1.
   - 4.4 bullet 2 (`n = 0`; `k = 0`) and the "Powers" bullet.
   - 6.1 bullet 2.
   - 6.3 bullet 1.

   Split them.

2. **N02** The Checks do not exercise every owned definition
   - 6.3's Checks for `RiordanGroup.toExpMatrix` test only the prose exponential-`A` corollary and
     the identity. None tests `toExpMatrix_mul` or injectivity, for example
     `[d, h][e, g] = [d e(h), g(h)]` for one numeric pair, or recovering `h` from columns 0 and 1.
   - No Check exercises `riordanAction` itself, for example `d ↦ d(h)` on one unit and one
     coordinate.

3. **N03** `riordanAction` repeats an existing Tau Ceti construction
   - It re-proves `map_mul'` from `subst_subst`. Tau Ceti at the pin has
     `TauCeti.FormalCoordinate.substAlgEquivHom : FormalCoordinate R →* (R⟦X⟧ ≃ₐ[R] R⟦X⟧)ᵐᵒᵖ` and
     `substAlgEquiv_mul` (`Coordinate/Basic.lean` lines 240, 269).
   - Citing `substAlgEquiv_mul` in 2.1's *Needs* and route would match the lesson "consume what
     exists at the pin". Defining the action through `substAlgEquivHom` is optional.

4. **N04** Some symbols have two meanings
   - `A` is both the coefficient `ℚ`-algebra (Conventions, Layers 5–6) and the `A`-series
     (Layers 1, 3).
   - `μ` is both the moments and the Möbius function in the Möbius-form corollary of 5.3 (line 557).

   Rename one of each pair in prose, for example `μ(π, ⊤)` to `Möb(π, ⊤)`.

## Questions for the author

- `PowerSeries.factorial_mul_coeff_pow` restricted to `ℚ`-algebras is ExponentialFormulaAndLabelledStructures
  1.1's first conclusion with `c m = m! [tᵐ] g`, after unfolding `partialBell`. The draft owns
  the every-ring generalization and routes it through 1.1 by universal coefficients. The family
  lesson "restating a sibling's result in another form counts as owning it" suggests one more
  sentence in *Scope*: this headline is 1.1 extended to every commutative ring, and not a
  restatement. Do you agree?
- The downstream lists of the filed wave-1 texts name more than this README consumes:
  - FormalLagrangeInversion lists 4.4 and `lagrangeSolution_eq_substInvOfIsUnit`.
  - StirlingLahAndBellNumbers lists its 4.1 (column-to-bivariate).

  This README uses neither, and after F02 it would not use FLI 4.1 for a Lean target. Should those
  downstream entries be trimmed in #4333/#4336, or should the README cite them, for example SLB 4.1
  as the `g = 1` case of the 6.2 row-polynomial corollary (already said in Scope, line 784)?

## Source issues

- None in the cited locators. Two source hypotheses are generalized away, and the README says so or
  the generalization is harmless:
  - Shapiro Theorem 4.1 (p. 70) assumes `a₀ ≠ 0`.
  - Shapiro Theorem 4.4 (p. 74) assumes a lower triangular array. 3.3 drops triangularity, which
    is still true.
- Shapiro's chapter 4 and 6 page offsets differ from chapter 3 (PDF index − printed = 19, 18 and 17
  in chapters 3, 4 and 6). All locators were checked against printed pages.

## What was checked

- **Compile.** `scratch_comb/compile.sh` on a copy: 67 `declaration uses sorry`, no other warning or
  error. A `pp.numericTypes` elaboration of `egf_eq_subst_exp_iff`, `sum_expRiordanArray_mul`,
  `factorial_mul_expRiordanArray`, `factorial_smul_egf_expRiordanArray` and `vars_partialBell`
  shows the intended scopes and casts (`(-1 : A) ^ (k - 1)`, `Icc 1 (n + 1 - k)`).
- **Statements.** Every headline at `n, k ∈ {0, 1, 2}`, plus:
  - For `exists_toMatrix_eq_iff_exists_aSequence` and `existsUnique_zSequence`: the junk
    `h(0) ≠ 0` (impossible under `h = X·A(h)`), and a zero matrix outside the group.
  - Python/sympy checks: Faà di Bruno, powers and `eval_partialBell_subst` for three random
    integer pairs `(f, g)` with `f(0) ∈ {−2, 3}`, `n, k ≤ 6`. The cumulant formula for the
    exponential, Poisson, normal and two-point laws. (6.2.16) for `[1, eᵗ − 1]`, and its failure for
    the ordinary recurrence. The `Z`-sequence identity for `(2 + t − t², t + t²)`. The 2.1, 1.2,
    4.4 and 5.2 negative controls (`−1/2`, `3/3/2`, `4x₁x₂`, `24` vs `36`). The Catalan rows. `h̄`
    for `t + t²`. All agree with the README.
- **Proof-check.** 21 declarations proved at the pins (F01).
- **Sources.** Locators read in the PDFs:
  - Shapiro et al.: Def 3.1 p. 47; Ex 3.2, 3.4 p. 49; Thm 3.1 p. 50; (3.1.2) p. 51; Thm 3.2 p. 52;
    (3.1.5) p. 57; §3.2 and Thm 3.6 p. 58; Thm 3.7 and Lagrange p. 59; Thm 3.8 and Bell subgroup
    p. 60; §3.3 pp. 63–64; Thm 4.1 p. 70; (4.1.2) p. 71; Thm 4.3 p. 72; Thm 4.4 p. 74; Thm 4.5
    p. 75; (6.1.1) p. 124; (6.1.2), group law and Ex 6.1 p. 125; Thm 6.1 p. 126; (6.1.5) and
    Thm 6.2 p. 128; Thm 6.6 p. 134; Cor 6.2 and (6.2.16) p. 137; pp. 153–154; p. 170.
  - Comtet: [3a]–[3a'] p. 133; [3b]–[3e] and Thm A p. 134; Thm B, [3g]–[3i'], scaling and boundary
    values p. 135; [3n'] p. 136; §3.4 Thm A [4c] p. 137; §3.7 Thm A [7e] p. 145, with
    `B(f∘g) = B(g)B(f)` for `h = f[g]`.
  - Charalambides: Def 11.2 (11.2), (11.4) p. 412; Thm 11.2 p. 414, (11.10)–(11.11) p. 415;
    Thm 11.4 (11.18) p. 420; Def 11.4 (11.22) p. 424; Ex 11.4 p. 426.
  - Pitman: (1.7) and Table 1.1 p. 16; (1.10)–(1.11) p. 17; Ex 1.2.4 p. 19; Ex 1.3.1 and (1.30)
    p. 21; (1.56) p. 29.
- **Owners and suppliers.**
  - Filed text on `dlmf` of FormalLagrangeInversion (4.1, 4.3, 7.2, downstream list) and
    StirlingLahAndBellNumbers (1.1, 1.4, 4.2, 6.1, 6.4, 4.1, downstream list).
  - #3561 at head 6386894 (1.1, 1.2, 2.1, 2.2; `egf`, `blockProductSum` verbatim) and #3906 at head
    ffbd870 (4.1), through the GitHub API.
  - On main: SpecialFunctionsOrthogonalPolynomialsGeneral 10.3 (Sheffer by `f(t) exp(x u(t))`,
    `f(0) = 1`, `u(0) = 0`, `u′(0) = 1`) and MathematicalStatisticsHigherOrderAndResampling 4.1
    (cumulants by recurrence). FreeProbability exists.
  - Open-PR titles were searched for overlapping keywords. #3204 ShotNoise has probabilistic
    cumulants only and does not overlap.
  - Mathlib at the pin: `Multiset.bell` with the counting statement still a TODO, analytic Faà di
    Bruno and `cgf`, no Bell polynomials or Riordan arrays.
  - Tau Ceti at the pin: no Riordan or Bell polynomials. `FaaDiBruno.lean` is analytic. Free
    cumulants only. `Lah.lean` is absent at the pin, as body.md says.
- **Names and paths.** Every Mathlib and Tau Ceti name cited exists at the pins (`#check` block
  compiles), and the three Tau Ceti paths exist at 2fd255d. Every README Lean-like code span is a
  declaration or `#check` in `Suggested.lean`. Wave-1 names do not appear as code spans.
- **Form.** README and Suggested.lean lines ≤ 100. No code span broken across lines.
  `metadata.toml` holds only `topic = "math.CO"`. No status words in the README, except the PR
  number (F03). The body.md title line has the right form, and the depends-on block names exactly
  #3561, #3906, #4333, #4336. lean-COMB commit 8341dcc is on origin/main.

## Response to pre-review (2026-12-06)

- **F01 fixed.** The reviewer's 21 proofs (scratch `P2.lean`) compile at the pins; I also proved
  `toMatrix_one` (`ext` and `simp only`) and `factorial_smul_egf_expRiordanArray` (`field_simp`).
  23 proved API lemmas; `#print axioms` shows no `sorryAx` for any of them. The README marks them
  "proved API" (1.1, 2.1, 2.2, 2.3, 6.1, with one sentence in 2.1), the module docstring lists
  them, and body.md gives 67 theorems = 44 admitted (44 `sorry`) + 23 proved.
- **F02 fixed.** The route is correct: `A = mk a` is a unit, `h := substInvOfIsUnit (X · A⁻¹)`,
  `subst_substInvOfIsUnit_right` and `subst_mul` give `h · A⁻¹(h) = X`, so `h = X A(h)`; and
  `coeff_one_substInvOfIsUnit` gives `h'(0) = a₀`. Rewrote 3.2's *Needs* and route
  (FLI 4.1 kept as a remark), the Layer 3 dependencies, the FLI 4.1 contract, the Mathlib
  contract, the `#check` block and body.md. #4333 stays in depends-on: FLI 4.1 and 4.3 are still
  used by the prose corollaries of 3.1, and 7.2 by 5.4.
- **F03 fixed.** Sentence moved to body.md ("Related work"); the PR is closed without merging
  (checked through the API), and the description says so.
- **C01–C06 fixed** as suggested. C05: §3.3, p. 64 (Lie structure remark) and Exercise 3.7, p. 66
  (pseudo-involutions) read in the text; total positivity dropped. C06: the three extra docstring
  locators removed.
- **N01 fixed** (bullets split). **N02 fixed**: Checks for `riordanAction` (Fibonacci image; order
  of the opposite action as negative control) and for `toExpMatrix_mul` (entry `(4, 1)`, `0` vs
  `−24` in the wrong order) and injectivity (recovering `t + t²`), script
  `notes/check_n02.py`. **N03**: `substAlgEquiv_mul` cited in 2.1 and the contract (definition
  unchanged). **N04**: `Möb(π, ⊤)`; Conventions note on the second meaning of `A`.
- **Question 1**: Scope sentence added (Not owned, ExponentialFormulaAndLabelledStructures bullet).
- **Question 2** (downstream lists of filed #4333/#4336): not touched here; left to the owner.
