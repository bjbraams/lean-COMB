Pre-review (independent, adversarial) of the retargeted draft `HadamardProductsAndDFiniteSeries`,
2026-12-06, against Mathlib `1b1ccf4` and Tau Ceti `2fd255d`.

Verdict: CHANGES NEEDED

**Summary.** Every Lean-named statement I tested is true as written, at small cases and in
characteristic `p`. `Suggested.lean` compiles at the pins with exactly 51 `sorry` warnings and
nothing else. Every Tau Ceti name consumed exists at `2fd255d` with the hypotheses the README states.
Every locator I opened matches its printed page. Two points need changing before filing:
- The Scope paragraph lists, as prose targets of this roadmap, results that Tau Ceti already proves
  at the pin (sums and negation of D-finite series) or that are two Tau Ceti lemmas composed.
- One Lean-named bullet attaches a conclusion that its Lean statement does not contain ("of
  degree one").

The border with DiophantineApproximationAndTranscendence §5.1 (question (a) of the brief) is drawn
the way the upstream bot has already accepted elsewhere: the general theorem is owned here and the
special case on main is cited as an instance. That is not a finding. Its wording is a small
correction (C05).

## Findings

1. **F01** (P2) The Scope paragraph claims Tau Ceti results as prose targets

   README line 692 reads: "Prose targets, each a one-line consequence of named targets or of Tau
   Ceti: sums, negation and scalar multiples of P-recursive sequences and of D-finite series (5.1,
   5.2)". The same claim appears in README line 524 ("The multiples `C c * f` … this is stated in
   prose") and in the docstring of `Suggested.lean` (lines 31–32, "the multiples of D-finite series
   (5.2, from Tau Ceti's closure lemmas)").
   - Sums and negation of D-finite series are `PowerSeries.IsDFinite.add` and
     `PowerSeries.IsDFinite.neg` at `2fd255d` (`TauCeti/RingTheory/PowerSeries/DFinite.lean`,
     lines 212 and 228 of the file; checked by `#check` in the compile).
   - `C c * f` is `isDFinite_polynomial` followed by `IsDFinite.mul`, two pinned lemmas composed.

   ROADMAP-LESSONS ("Ownership and overlap") rules out any target that is proved in Tau Ceti, and
   any target that is one or two existing lemmas composed; two owners of one theorem is a P2.

   Smallest fix: in line 692 keep only "sums, negation and scalar multiples of P-recursive
   sequences (5.1)". For D-finite series, say in 5.2 that these closure properties are consumed from
   Tau Ceti: "`C c * f` is D-finite by Tau Ceti's `PowerSeries.isDFinite_polynomial` and
   `PowerSeries.IsDFinite.mul`", without "this is stated in prose". Drop the clause "and the
   multiples of D-finite series (5.2, …)" from the `Suggested.lean` docstring.

2. **F02** (P2) 3.1 attaches "of degree one" to `Sequences.IsRational.isAlgebraic`, which proves
   only `IsAlgebraic K[X] f`

   README lines 282–283: "**Rational series** (`Sequences.IsRational.isAlgebraic`): a rational
   series is algebraic, of degree one [EC2, p. 174]". The Lean statement (`Suggested.lean`, Layer
   3) concludes `IsAlgebraic K[X] f` and says nothing about a degree. The README's own
   conventions, and CLAUDE.local, require every conclusion attached to a Lean-named bullet to be a
   conjunct.

   Smallest fix: drop ", of degree one" from the bullet. The proof route already exhibits the
   degree-one polynomial `Q • Y − P`. If the degree matters, give it its own bullet without a Lean
   name.

## Small corrections (non-blocking)

1. **C01** "Beyond this roadmap": the Lipshitz sentence (lines 801–803) has no characteristic
   qualifier, and Lipshitz has no locator. "The diagonal of a rational series in three or more
   variables is D-finite but need not be algebraic" is false as written in characteristic `p`. There
   every such diagonal is algebraic, which is EC2 Exercise 6.11(b), p. 234, quoted two bullets
   earlier, and Furstenberg's theorem. Add "over a field of characteristic `0`". Cite D-finiteness
   as [EC2, Exercise 6.61(a), p. 267]; its solution (p. 312) attributes it to L. Lipshitz, J.
   Algebra 113 (1988), 373–378. Add that paper, or EC2 alone, to the References.

2. **C02** "Beyond this roadmap": the Furstenberg converse (lines 803–805) is cited by title
   only, with no locator. EC2 Notes, p. 230, credits Furstenberg [108] only with Theorem 6.3.3
   itself. Either give the paper with year, journal and the proposition that proves the converse,
   after reading it, or drop the attribution and state the converse without a source. Also say
   over which fields it holds, or answer Q2.

3. **C03** 4.2, proof route: the ring that holds `G` and `r/g` is not named, and the identity as
   written does not live in `A⟦s⟧`. After `x = s`, `y = t/s` the series `G` has the terms
   `tʲ sⁱ⁻ʲ` with `i < j`, so `G ∉ A⟦s⟧`. Stanley works in `K[[s, x/s]]`, (6.23), p. 195. The
   distinguished `g = sᵏ + (terms with coefficients in tA)` is not invertible there once `k ≥ 2`
   (`t s⁻²` is not in that ring). So "G · R = N" and "r/g has an expansion in negative powers of `s`
   only" have no common home. lean-COMB (`COMB/DFinite/Diagonal.lean`, docstring) avoids this by
   substituting `(s, t) = (x, x y)` and working with `G · R(x, x y) = N(x, x y)` in `K⟦x, y⟧`. Write
   the route in that form, or name the ambient ring.

4. **C04** Kauers–Paule assume characteristic `0` throughout. KP p. 20 says "throughout the rest of
   this book, 𝕂 refers to a field … of characteristic zero". 3.1 cites [KP, Theorem 6.3(2), p. 124]
   and [KP, Theorem 6.3(5), p. 124] for statements made over every field. Add "(in characteristic
   `0`)" after those two citations. The routes given already work over every field.

5. **C05** DAT §5.1 border, wording:
   - Scope (line 711) and body.md say that §5.1 "records" the P-recursive equivalence for
     `k ⊂ ℂ`. On main it is an API target of §5.1 ("Its API includes … For f with coefficients in
     k: D-finite over k iff the coefficient sequence is P-recursive", line 2869 of its README).
     Say "lists as an API target".
   - Put a pointer at the 5.1 bullet itself: "the case `k ⊂ ℂ`, `K = k` is the item of
     DiophantineApproximationAndTranscendence §5.1". This mirrors the pattern the bot accepted
     for SplinesAndMultiresolution vs ClassicalApproximationSpaces, where the general object is
     owned here and the instance on main is cited.
   - The draft's general form contains the §5.1 item. The case `K = ℂ` with coefficients in `k`
     is also covered, because the statement allows any `k`-algebra `K`.

6. **C06** Two owned definitions have one Check each: `hadamardBilin` (1.1, the bilinear
   instance) and `diagonalLinearMap` (1.2, the linear instance). The standing rule is at least
   three per owned definition with a negative control. Add, for example:
   - `hadamardBilin X (1 + 2X + 3X²) = 2X`, a coefficient check;
   - `hadamardBilin (c • f) g = c • hadamardBilin f g` at a concrete `c`;
   - a negative control: `hadamardBilin 1 ≠ LinearMap.id` (`hadamardBilin 1 X = 0`);
   - for `diagonalLinearMap`, the kernel contains `x` and `y`, and `diagonalLinearMap (x y) = X`
     shows that it is not the zero map. The not-multiplicative Check of 1.2 can be cited.

## Format notes (non-blocking)

1. **N01** Six theorems in `Suggested.lean` ask an implementer for nothing, which is the bot's N03
   pattern from the SplinesAndMultiresolution review. I checked them at the pins:
   - `hadamardBilin_apply`, `diagonalLinearMap_apply` and `mem_dfiniteSubalgebra` hold by `rfl`
     or `Iff.rfl`;
   - `coeff_hadamard` and `coeff_diagonal` are `coeff_mk _ _`;
   - `diagonal_powerSeries` is `by ext n; simp [MvPowerSeries.diagonal]`.

   Either keep them as `@[simp]` API, saying in the docstring that they are definitional, or turn
   them into proved `example`s. Also adjust the count of "51 Lean-named headline theorems" in
   body.md accordingly.
2. **N02** Several Checks carry more than one fact per bullet:
   - 1.2: `e^y/(1 − 2x)` and `(1 − 3xy)⁻¹`;
   - 2.1: the shifts of `(1 − 2X)⁻¹` and of `exp ℚ`;
   - 2.3: three rational series in one bullet;
   - 3.1: Catalan and `B`, and `1/C` and `B′`;
   - 4.2: characteristic `2` and characteristic `3`;
   - 5.2: `ZMod 2` vs `ℚ`.

   Split them.
3. **N03** The Mathlib contract list ("From Mathlib") omits `Submodule.map₂`, which carries the
   proof of 2.2, and also `Polynomial.Monic`, `Algebra.IsIntegral`, `MvPowerSeries.rename`,
   `MvPolynomial.rename`, `PowerSeries.coeff_mk`, `PowerSeries.coeff_rescale`,
   `PowerSeries.coeff_monomial`, `PowerSeries.coeff_map`, `MvPowerSeries.coeff_one`,
   `Polynomial.coeff_map`, `PowerSeries.inv` and `MvPowerSeries.inv`. All of them are `#check`ed
   in `Suggested.lean` and used in Needs or routes.
4. **N04** The code span `Ideal.span {X}` (4.2 route and the contract) is the one Lean-like span of
   the README that does not occur in `Suggested.lean`. Add `#check @Ideal.span`, or write the
   ideal in prose.
5. **N05** Checks such as "`p ∣ (n + 1)(n + 2) ⋯ (n + p)` for `p ∈ {2, 3, 5, 7}` and `n < 200`"
   report a computer run rather than an explicit instance. One instance with its value, for
   example `n = 4`, `p = 3`: `5·6·7 = 210 = 3·70`, would make them checkable by eye.

## Questions for the author

1. **Q1** body.md says that Tau Ceti after the pin has `PowerSeries.isDFinite_iff_pRecursive` "at
   the same generality". The bot may read that sentence and ask why 5.1 is still a Lean-named
   target. Should body.md say explicitly that the owner's pin rule is the reason? It could add that
   the body of `IsPRecursive` is verbatim the right-hand side of Tau Ceti's statement (checked
   against origin/main `DFinite/Basic.lean`, line 605), so that adopting it later is a rewrite of
   one `Iff`.
2. **Q2** Over which fields is the Furstenberg converse (every algebraic series is the diagonal of
   a bivariate rational series) meant to be stated? Furstenberg's construction needs a simple root.
   The general case in characteristic `p` is usually credited to Denef–Lipshitz (J. Number Theory 26
   (1987); see EC2 p. 312).

## Source issues

- EC2 (2nd ed.) printed page = PDF page − 16 throughout Chapter 6. All EC2 locators of the README
  match: Def. 6.1.1 p. 174; p. 176; Prop. 6.1.11 p. 182; (6.12) p. 183; Def. 6.3.1 and Ex. 6.3.2
  p. 194; Thm. 6.3.3 p. 195; Prop. 6.4.1 p. 203; Ex. 6.4.2, (6.34), Prop. 6.4.3 p. 204; Ex. 6.4.4,
  Prop. 6.4.5, Thm. 6.4.6 p. 205; Note p. 206; Thm. 6.4.9 p. 207; Thm. 6.4.10 p. 208; Thm. 6.4.12
  p. 210; Exercises 3 and 11 pp. 233–234.
- EC1 Prop. 4.2.5 and the definition of the Hadamard product: printed p. 471 (PDF 485). That is
  correct. ClassicalArithmeticCompletion §2.26's own locator "Section 4.1, p. 535" for EC1 Theorem
  4.1.1 looks wrong: Theorem 4.1.1 is on printed p. 464, PDF 478. This is not this draft's
  problem, but the draft should not copy it.
- FS Def. B.1 and the remark on `tan`, `sec` p. 748; Thm. B.2 and Note B.12 p. 749. KP Thm. 6.3
  p. 124. Lando Thm. 2.4 p. 24; Thms. 4.15 and 4.17 p. 57. Melczer Prop. 2.14 p. 60, Prop. 2.15
  p. 61, Prop. 3.7 p. 103. All match.
- Not verified: the Furstenberg paper (not in References; see C02).

## What was checked

- Compile: `scratch_comb/compile.sh` on a copy of `Suggested.lean`. There are 51 `declaration uses
  sorry` warnings and no other messages, with autoImplicit off.
  - Separately: `pp.numericTypes` on the order statements;
  - the `Algebra K[X] (MvPowerSeries Unit K)` instance in `isAlgebraic_subst` and `IsDFinite.subst`
    is `PowerSeries.algebraPolynomial` (checked by `rfl`);
  - `mk_one_hadamard` is provable by `ext; simp`.
- Tau Ceti at `2fd255d`: `IsDFinite`, `.add`, `.neg`, `.mul`, `isDFinite_polynomial` (with `k`
  explicit), `isDFinite_algebraMap`, `isDFinite_exp` (`[Algebra ℚ K]`),
  `isDFinite_iff_exists_smul_iterate_mem_span`, `smul_derivative_mem`,
  `Submodule.exists_smul_mem_of_forall_exists_smul_mem` and `PowerSeries.swap`. All exist in the
  stated files with the stated hypotheses. No Hadamard product, diagonal or P-recursive predicate
  exists at the pin. Post-pin names in body.md exist at Tau Ceti origin/main `9704c2d`.
- Mathlib at `1b1ccf4`: every `#check` resolves. No Hadamard product, diagonal or rational
  predicate exists for power series.
- Statements at small cases:
  - `r = 0` in `exists_equation_add_le` and `exists_equation_mul_le`: a nonzero `p₀ ∈ k[X]` maps
    to `Xᵐ` times a unit in `K⟦X⟧` for every `k`-algebra `K`, so `f = 0`, and both bounds hold,
    including `0 · s = 0`.
  - `natDegree P = 0` makes `exists_equation_le_natDegree` vacuous. At `natDegree P = 1`, order
    `≤ 1` comes from `u v f′ − (u′v − u v′) f = 0`.
  - The Catalan series attains the order bound: `C′/C = a + b√(1−4X)` with
    `b = −1/(2X(4X − 1))` (sympy).
  - Characteristic `p` for `isDFinite_of_charP`, `isPRecursive_of_charP` (`Xᵖ − X`) and the
    tails item (`∏ (X − j)` is a nonzero polynomial in every characteristic).
  - `σ` empty for the diagonal; `a = 0` in both rescaling items.
  - The binomial identity of 4.1 at `m = 2`, `a = 3`, `g = C`, and in characteristic `p` for
    `m ≥ p` (both sides `0`).
- README Checks recomputed exactly (python3 -I, sympy): Fibonacci squares; the Delannoy diagonal,
  directly from `1/(1 − x − y − x y)`; `C(2n, n)` mod 2 and the mod 3 identity `(1 − X) y² = 1`;
  Catalan algebraic and differential equations (homogeneous and inhomogeneous); Motzkin values and
  equation; `1/C = 1 − X C`; `B′ = 2B/(1 − 4X)`; the `n!` equations of order one and two; the
  harmonic recurrence; `(2X² − 1) y″ + 8X y′ + 4y = 0` for `(1 − √2 X)⁻¹`;
  `(1 − X)² y′ = y` for `exp(X/(1 − X))`; `(1 − X) y′ = (2 − X) y` for `eˣ/(1 − X)`. All agree.
  Scripts are in `scratch_comb/work/prereview/HadamardProductsAndDFiniteSeries/`.
- Owners:
  - Main: keyword search over all READMEs (P-recursive, IsDFinite, D-finite, Christol, algebraic
    series, Hadamard product of). Only ClassicalArithmeticCompletion (§§2.26, 2.34, 2.59,
    2.67–2.68, 2.75), DiophantineApproximationAndTranscendence §5.1 and Part II (§§0.4, 4.1), and
    PCurvature (which defers D-finite series to DAT) border this draft.
  - Open PRs (API patch text): #3904, #2712, #3561 and #3472. None owns a target of the draft.
  - The local copy of `Sequences.IsRational` is verbatim from CAC `Suggested.lean`.
- Form: no README line over 100 characters, no odd backtick count on any line, no status words,
  `metadata.toml` only `topic`. The prior-formalization commit `8341dcc` is on lean-COMB
  origin/main, its seven module paths exist, the named declarations occur, and `COMB/DFinite` has no
  `sorry`.

## Response to pre-review (2026-12-06)

- **F01** Fixed. Scope keeps only sums, negation and scalar multiples of P-recursive sequences as
  prose targets; 5.2 says that sums, negation and `C c * f` for D-finite series are consumed from
  Tau Ceti (`IsDFinite.add`, `.neg`, `isDFinite_polynomial` with `.mul`), not targets; the
  `Suggested.lean` docstring clause on multiples of D-finite series is dropped.
- **F02** Fixed: ", of degree one" dropped from 3.1.
- **C01** Fixed: "over a field of characteristic `0`"; D-finiteness cited as [EC2, Exercise
  6.61(a), p. 267] (read; PDF p. 283); EC2 References list updated. Lipshitz's paper not added
  (EC2 alone is cited).
- **C02** Fixed by replacing the unlocated attribution with a located statement: [Me,
  Proposition 3.8, p. 108] (simple root `P_Y(0, 0) ≠ 0`, `f(0) = 0`, stated over `ℚ`) and Melczer's
  remark on p. 109 that Furstenberg's proof works over any integral domain. This also answers Q2
  (the field hypothesis is replaced by the simple-root hypothesis). Two instances checked in
  `notes/furstenberg_check.py`.
- **C03** Fixed. The route now names the injective homomorphism `φ : A⟦s⟧ → K⟦x, y⟧`,
  `s ↦ x`, `t ↦ x y`, uses `F · φ(R) = φ(N)` with `R = sᴰ Q(s, t/s)`, `N = sᴰ P(s, t/s)`, and
  proves `diagonal (F − φ(q)) = 0` from `(F − φ(q)) · φ(g) = φ(r)` by induction on the
  `t`-exponent. Tau Ceti `PowerSeries.swap` is no longer used and was removed (Needs, contract,
  import, `#check`, body.md).
- **C04** Fixed: "in characteristic `0`" after both KP citations (KP p. 20 checked).
- **C05** Fixed: "lists as an API target" in Scope and body.md; pointer at the 5.1 bullet.
- **C06** Fixed: three further Checks for `hadamardBilin` (coefficient, scalar, negative control
  `hadamardBilin 1 X = 0`) and two for `diagonalLinearMap` (negative control against the
  total-degree convention; `diagonalLinearMap (x y) = X`).
- **N01** Fixed: the six definitional lemmas are proved in `Suggested.lean` (`coeff_mk`, `rfl`,
  `Iff.rfl`, `ext; simp`) and marked `@[simp]`; docstring and body.md counts updated (51 named,
  45 `sorry`).
- **N02** Fixed: all listed Checks split, one fact per bullet.
- **N03** Fixed: the listed names added to the Mathlib contract; `Submodule.map₂` also in 2.2
  Needs, `Polynomial.Monic` and `IsAdicComplete` in 4.2 Needs.
- **N04** Fixed: the ideal is written in prose ("the ideal generated by `X`").
- **N05** Fixed: explicit instance `n = 4`, `p = 3`: `5 · 6 · 7 = 210 = 3 · 70`.
- **Q1** body.md now says in one sentence that 5.1 is owned because the equivalence is not at the
  pin, and that `PowerSeries.isDFinite_iff_pRecursive`
  (`TauCeti/RingTheory/PowerSeries/DFinite/Basic.lean`, origin/main) would discharge it when the
  pin moves. README unchanged on this point.

Compile after fixes: 45 `declaration uses sorry` warnings, no other messages. README lines
≤ 100, no odd backtick line, every Lean-like README code span in `Suggested.lean`.
