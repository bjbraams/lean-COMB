Pre-review (independent, bot format) of the draft `~/lean-COMB/Roadmaps/HypergeometricTermsAndCreativeTelescoping/`
(README.md 860 lines, Suggested.lean 645 lines, body.md), 2026-12-06.

Verdict: CHANGES NEEDED

**Summary.** I found no false statement. Every Lean-named headline I tested at small and degenerate
cases holds (proofs sketched or computed below), the 49 `sorry` count and the 21 owned definitions
match body.md, and the file compiles at the pins (Mathlib `1b1ccf4`, Tau Ceti `2fd255d`) with only
`sorry` warnings. Every number in the Checks that I recomputed is right, and so is every PWZ and
Kauers–Paule locator I read. Changes are needed for one P2 finding. The bivariate predicates
`HasShiftQuotients` and `IsHypergeometricTerm₂` accept any function supported on a line,
because a representation `P/Q` may have a denominator that vanishes on that line. This is weaker
than the Kauers–Paule definition the README cites, and a Lean probe confirms it. There are seven
small corrections and five format notes.

## Findings

1. **F01** (P2) `HasShiftQuotients` / `IsHypergeometricTerm₂` (4.2) and "realizes the data" (4.3)
   accept arbitrary values along a line, so the bivariate definition is not the Kauers–Paule one

   `HasShiftQuotients F u v` (Suggested.lean:419–424) allows any representation `u = P₁/Q₁`,
   `v = P₂/Q₂`, and asks for the cleared relations at every `(n, k)`. A representation with a
   common factor lets `Q₁`, `Q₂` vanish on a whole line, and there the relation constrains
   nothing. Example: for every `g : ℤ → ℚ`, `F(n, k) = [n = 0] g(k)` satisfies
   `IsHypergeometricTerm₂ F` with `u = v = 1`, `P₁ = Q₁ = P₂ = Q₂ = X 0`. Both relations read
   `0 = 0`, since `F(n + 1, ·) = 0` and `n F(n, ·) = 0`. So `[n = 0] (k! + 1)` is a "bivariate
   hypergeometric term", although its `k`-shift quotient at `n = 0` is not rational. I proved this
   in Lean against the draft's definitions (scratch file
   `scratch_comb/work/prereview/HypergeometricTermsAndCreativeTelescoping/Q.lean`: the `example`
   compiles). In the same way, `[n = 0] g(k)` "realizes" the binomial data of 4.3 for every `g`
   (`P₁ = X 0 (n + 1)`, `Q₁ = X 0 (n − k + 1)`, and similarly for `v`). The Check "so `C(n, k)`
   realizes them" (line 513) therefore does not single out `C(n, k)`.

   Kauers–Paule, p. 93, the locator given for both definitions, ask for
   `a_{n+1,k} = u(n, k) a_{n,k}` "for all n, k where u(n, k) … defined", that is, with the
   reduced rational function. Their univariate definition (p. 90) works the same way. The
   univariate analogue in this roadmap is harmless, because a nonzero `p` has finitely many
   natural roots and 1.1 absorbs them. In two variables the exceptional set is a curve, which can
   contain infinitely many lattice points.

   The theorems are not false. 4.2 `compat` carries a density hypothesis, and 5.4 concludes only
   off the curve `D = 0`, which contains the zero sets of the `Q`s. But a definition named after a
   standard notion that accepts non-examples is the "plausible wrong definition" a reviewer will
   flag. Two fixes, either sufficient:
   - (a) keep the definitions, say in Conventions and in 4.2 that the relations carry information
     only off the zero curves of `Q₁`, `Q₂`, so the predicate is weaker than Kauers–Paule's (cite
     it as "adapted from"), and add the Check `[n = 0] (k! + 1)` as a non-example that the
     predicate accepts;
   - (b) strengthen the definition: require `P₁, Q₁` and `P₂, Q₂` relatively prime
     (`IsRelPrime` in the UFD `MvPolynomial (Fin 2) K`; `IsCoprime` is too strong there), or put
     the density condition of `compat` into `IsHypergeometricTerm₂`.

   Either way the 4.3 Check should say what "realizes" pins down: `C(n, k)` is one realization,
   not the realization.

## Small corrections (non-blocking)

1. **C01** The route of 2.1 has the shift with the wrong sign (line 231). A common root of `f(X)`
   and `g(X + h)` is an `α` with `f(α) = 0` and `g(α + h) = 0`, so `β = α + h`, not
   `β + h = α`. The README's own Check (`f = X`, `g = X − 3`, `h = 3`) has `α = 0`, `β = 3`.
   The conclusion "each pair fixes `h`" is unaffected.

2. **C02** 1.3 says "Each with explicit `(p, q)`, over any field" (line 169), but the five
   statements carry `[CharZero K]`, and must, since `IsHypergeometricTerm` does
   (Suggested.lean:117–138). Replace "over any field" with "in characteristic `0`" or drop it.

3. **C03** The Summary attaches two conclusions to Gosper's theorem that no target states. First,
   "Every hypergeometric `z` with `z(k + 1) − z(k) = t(k)` is `y(k) t(k)` for a rational
   function `y`" (line 8). 3.2 gives only `v(k) z(k) = u(k) t(k)`, so `z = (u/v) t` holds where
   `v(k) ≠ 0`, that is, for large `k`. Second, "every hypergeometric antidifference agrees with it
   up to an additive constant at all large `k`" (lines 14–15). Add "for large `k`" to the first,
   and make the second a prose target in 3.4 (two antidifferences differ by a sequence with zero
   difference beyond the exceptional `k`), or drop it.

4. **C04** The description of SpecialFunctionsGeneralizedHypergeometric 6.4 in the one-sided
   bullet of 6.2 (lines 676–678) does not match that section. 6.4 on main concludes
   `S(c + 1) = ρ(c) S(c)` from a WZ pair in the continuous parameter `c`, normalized by `ρ(c)`.
   That conclusion needs the boundary term at `k = 0` to vanish, so it is not an example of "sums
   over `k ≥ 0` whose boundary term at `k = 0` does not vanish". Either drop "as in … 6.4", or say
   that 6.4's recurrence is the case `G(n, 0) = 0` of the one-sided form, with
   `n ↦ t_k(c₀ + n)/∏ ρ`.

5. **C05** The module docstring's list of prose targets (Suggested.lean:27–34) is not the
   README's list. It omits these prose-only claims: WZ pairs form an additive group (6.1); the
   terms `∏(aᵢ)ₖ/∏(bⱼ)ₖ zᵏ/k!` are hypergeometric (1.3); every shift is an automorphism (4.1);
   the cocycle makes `ρ(1, 0)`, `ρ(0, 1)` compatible (4.3); `ρ(j, 0) = ∏_{i<j} ρ(1, 0)(n + i, k)`,
   used to feed 5.3 into 5.4 (the paragraph after 5.5); and the Summary statement of C03. Add them,
   one clause each, or drop them from the README.

6. **C06** `exists_annihilator` and `exists_telescoper_of_annihilator` carry `hF : F.poly ≠ 0`
   (Suggested.lean:518, 530), which neither statement needs. For `P = 0` every `ρ(j, i)` is `0`:
   `c = 1` annihilates, and `a = (1)`, `R = 0` is a telescoper (as 5.3 itself notes). The lessons
   ask for exactly the hypotheses needed. Drop `hF` and treat `P = 0` in the route, or say why it
   is kept.

7. **C07** The *Needs:* lines and the supplier contract disagree on Mathlib lemmas. The contract
   gives `Polynomial.eq_zero_of_infinite_isRoot` as used in 3.2, and
   `Polynomial.isCoprime_iff_aeval_ne_zero` as used in 2.3 and 3.3, but the *Needs:* lines of
   3.2, 2.3 and 3.3 omit them. Internal sections are also missing: the paragraph after 5.5 uses
   5.3, 5.4 and 4.3 (`shiftRatio_add`, for `ρ(j, 0)` as a product); 6.1 uses 5.3; 6.2's
   finite-support remark uses 5.5. Make the two lists agree. Also, `LinearMap.pi` (1.4) is listed
   under "Two variables" in the contract.

## Format notes (non-blocking)

1. **N01** Several Check bullets carry more than one fact: 1.4 (third bullet, three kernels), 4.1
   (first bullet, three identities), 4.3 (second bullet, four values), 3.5 (Example 5.4.1:
   solutions, bound and kernel), 6.2 (one-sided bullet with a negative control inside). Split
   them, one fact per bullet.

2. **N02** Two Checks rest on unnamed random samples: 2.1 (200 random polynomials) and 3.5 (400
   random triples). The lessons ask that a sampled Check name its cases. Replace each with an
   explicit instance. For example, `f = X³ + 2X² + 5`, `r = 3`: the coefficient of `X²` in
   `f(X + 3)` is `2 + 3·3·1 = 11`. Or name the seed and script in `notes/`.

3. **N03** The one-sided Check of 6.2 uses `C(n, k − 1)` on `ℕ × ℕ` (line 682). At `k = 0`,
   truncated subtraction gives `C(n, 0) = 1`, but the Check needs `G(n, 0) = 0`. Write
   "`G(n, 0) = 0` and `G(n, k) = −C(n, k − 1)/2^{n+1}` for `k ≥ 1`".

4. **N04** Some owned definitions have fewer than three Checks or no negative control (local
   rule): `IsGosperForm` (add a non-example, e.g. `r = (X + 3)/(X(X + 1))` with `a = X + 3`,
   `b = X(X + 1)`, `c = 1`, which fails shift-coprimality at `h = 3`), `IsHypergeometricTerm₂`
   (one Check; F01 provides a second), `RatFunc₂.polyShift` (none).

5. **N05** "Exact supplier contracts" has a `### From SpecialFunctionsGeneralizedHypergeometric`
   section for a roadmap that, as that section says, supplies nothing; the SFH section supplies
   only a Check. body.md lists both under "Suppliers. On main:" and then says SFGH is "not a
   supplier". Keep SFGH in Scope only (it is named there), or rename the body.md heading to
   "Roadmaps on main named in the README".

## Questions for the author

- `gosperDegreeBound` and Case 2 use `coeff (natDegree − 1)`. Mathlib's vocabulary for this
  coefficient is `Polynomial.nextCoeff`, which is `0` for constants rather than the constant term.
  For `deg a = deg b = 0` both give `B − A = 0`, so nothing changes mathematically. Would you use
  `nextCoeff` (Use Mathlib's vocabulary)?
- The sibling draft HadamardProductsAndDFiniteSeries owns P-recursive sequences, of which
  hypergeometric terms are the order-1 case. If it is filed first, Scope should name it in prose
  (with a depends-on only if consumed); at present the README describes the content without
  naming it, which is right for an unfiled draft.

## Source issues

- **Gap** in Petkovšek–Wilf–Zeilberger at p. 77 (definition of a hypergeometric term over `K`):
  the source says "there are polynomials `p(n), q(n)` … such that `p(n) t_{n+1} = q(n) t_n`",
  without `p ≠ 0`; it should require `p ≠ 0` (with `p = q = 0` every sequence qualifies); the
  README adds `p ≠ 0` and cites p. 77; affects the definition.
- **Gap** in Kauers–Paule at p. 93 (similarity): the source says that two hypergeometric
  sequences are similar if and only if their sum is hypergeometric, without nonvanishing
  hypotheses; it should be for eventually nonzero sequences (the README's own negative control,
  `1_{0}` and `1`); affects a stated result (the README states it correctly).
- PWZ (7.1.4), p. 124: the leading minus sign of `R` is lost in the text layer. The WZ equation
  holds with it and fails without it (recomputed), as the README says.

<details><summary>What was checked</summary>

- Compilation: `scratch_comb/compile.sh` on a copy, 49 `sorry` warnings and nothing else (3.7 s).
  `#check` with `set_option pp.numericTypes true` of `exists_annihilator`, `IsGosperForm.sub_eq`,
  `natDegree_cases_of_gosperOp_eq`, `HasShiftQuotients.exists_telescoping`,
  `IsWZPair.tendsto_sum_Ico_companion`, `factorialRatio`: all binders typed as intended, no
  `∃ x > 0` traps, big operators parenthesised. Every `#check` name exists at Mathlib `1b1ccf4`.
  Every Lean-like code span of the README occurs in Suggested.lean (script). Lines ≤ 100; no odd
  backtick counts; metadata.toml is `topic = "math.CO"` only; no status words.
- Statements checked by hand or by computation, including degenerate cases: all of 1.1–1.4 (the
  dichotomy, uniqueness of `q/p`, inv with `0⁻¹ = 0`, dilation products, the sum/similarity iff in
  all three cases, the dimension bound and the equality condition); 2.1 (the second coefficient at
  `d = 0, 1`, `f = 0`); 2.2 existence over every field (minimization route, including
  characteristic `ℓ` with `q/p = X/(X + 1)`, `q = 0`); 2.3 (cleared lemma with `b, B, C, a, A = 0`);
  3.1–3.5 (Gosper-summable implies hypergeometric with both cases `q = p` and `q ≠ p`; soundness
  identity; both directions of Gosper's theorem; Case 1 and Case 2 over every field, including
  `a = b = 0`, `deg a = 0` and `x = X^ℓ` in characteristic `ℓ`; the bound; the kernel); 4.1–4.3
  (compat via `N(n, k) F(n, k) = 0` at every point; the factorial-ratio cocycle for
  `d, e ∈ [−4, 4]` with sympy; shift ratios of the binomial data); 5.1 (the box count
  `(I + 1)(J + 1) > M + 1` holds for every `α, β, deg_k P`; the bounds are those proved without
  `sorry` in lean-COMB `SisterCeline.lean` at 8341dcc); 5.2 route; 5.4 (the junk-value failure set
  is exactly `k ∈ {n, n + 1}` for `n < 8`); 5.5; 6.1–6.3.
- Numbers recomputed (`checks.py`, `fr.py` in scratch): PWZ Example 5.2.1 (`z(0..3)`, 12 steps);
  `∑_{k<6} k·k! = 719`; Kauers–Paule `m = 1/2` (`35/128` three ways); the Vandermonde certificate
  and its opposite sign; Franel `1, 2, 10, 56, 346, 2252` and the order-2 recurrence for `n ≤ 12`;
  Example 7.1.1 WZ equation with and without the sign, `∑ₖ F = 1` for `n ≤ 5`; companion sums
  `−1.000…` (50 digits) for `k = 1..4`; the `2ⁿ` pair; the negative control `(C(n, k), C(n, k − 1))`;
  the 4.2 binomial relations on `n ≤ 8`, `−4 ≤ k ≤ 12`; 1.3 for `n ≤ 6`, `k < 15`; independence of
  `ρ(0, 0..5)`.
- Locators read in the PDFs (printed page = PDF page − 15 for PWZ, − 8 for Kauers–Paule):
  PWZ (4.4.1) p. 64; Theorem 4.4.1, (4.4.3) and `1/(n² + k² + 1)` p. 65; (5.1.3) p. 76; p. 77
  (definition, (5.2.1), (5.2.3)–(5.2.4)); (5.2.6), Theorem 5.2.1 p. 78; p. 79; Example 5.2.1
  p. 80; Step 2 p. 82; Theorem 5.3.1, Lemma 5.3.1 p. 84; Corollaries 5.3.1–5.3.2, Example 5.3.2
  p. 85; p. 86 family; Case 1/2, (5.4.1)–(5.4.3) pp. 86–87; Example 5.4.1, Step 3.1, Example
  5.5.1 p. 88; Example 5.5.2 p. 89; (6.1.3) p. 104; (6.1.4) p. 105; Theorem 6.2.1 and proof
  pp. 107–108; (7.1.2), Example 7.1.1 p. 124; (F1), (G1), (G2) p. 126; Theorem 7.1.1, (7.1.7),
  (7.1.8) p. 127. Kauers–Paule p. 90 (definition), p. 92 (closure), p. 93 (similarity,
  bivariate, compatibility), p. 94 (proper, Section 5.3 dimension), p. 96, pp. 101–102 (Gosper
  form, Gosper equation, the `m` example), Theorem 5.1 p. 107; Sections 5.4 (pp. 98–103), 5.5
  (pp. 103–107) boundaries.
- Owners: main (`git grep` for Gosper, Zeilberger, creative telescoping, hypergeometric term,
  Sister Celine, WZ pair, P-recursive, Wilf, antidifference, shift quotient): only SFGH 4.3–4.5,
  5.1, 6.4 use WZ/Zeilberger as proof methods for named sums; SFH 4.2 Chu–Vandermonde and CAC 2.59
  verified at the cited sections. Open PRs (`open-prs.tsv` titles): none relevant. Tau Ceti at
  `2fd255d`: no hypergeometric, Gosper, Zeilberger or WZ material; `PowerSeries.IsDFinite` exists
  at the pin (the README's prose mention is accurate). The post-pin names in body.md exist on
  Tau Ceti `origin/main` and not at the pin. lean-COMB 8341dcc is on `origin/main`, has no
  `sorry` in `COMB/Hypergeometric/`, and the declarations and hypotheses described under "Prior
  formalization" match (spot-checked: `exists_representation`, `sub_eq_of_eq`,
  `natDegree_le_or_eq`, `exists_annihilator`, `sum_mul_finsum_eq_zero_of_telescoping`).
- body.md: counts (49 `sorry`, one proved helper, 21 definitions), pins, no depends-on (correct:
  no open PR consumed), and the post-pin section all match the head.

**Not verified.** The end pages of PWZ Section 6.3 (pp. 108–111), Chapter 8, Theorem 4.5.1 and
Sections 7.3–7.4 (all under "Beyond", cited without equation numbers; I confirmed that the
sections exist). Kauers–Paule Section 5.4, p. 99 (rationality of the antidifference) was read only
in outline. The 1.4 dimension Checks on `[0, 40]` and the 400 random triples of 3.5 were checked by
argument, not recomputed.

</details>

## Response to pre-review (2026-12-06)

- **F01.** Fixed by strengthening the definition (route (b)). `HasShiftQuotients` now requires
  reduced representations, `IsRelPrime P₁ Q₁` and `IsRelPrime P₂ Q₂` in
  `MvPolynomial (Fin 2) K`. Two relatively prime bivariate polynomials have finitely many common
  zeros, so the cleared relations constrain `F` at all but finitely many points; the README (4.2)
  states this, cites Kauers–Paule p. 93 "in cleared form" and says where the cleared form differs
  (on the zero curve of `Q₁` it forces `F = 0`, which K–P leave open). The theorems are unaffected:
  `HasShiftQuotients` occurs only as a hypothesis (`compat`, `exists_telescoping`) and in the
  definition of "realizes", and no target concludes it. The probe of `Q.lean` no longer compiles
  against the new definition, and `IsRelPrime (X 0) (X 0)` is refuted in Lean
  (`scratch_comb/work/HypergeometricTermsAndCreativeTelescoping/Q2.lean`). New Checks: the
  non-example `[n = 0] g(k)`, `g(k) = k! + 1` (with proof), and its acceptance without
  `IsRelPrime` (two bullets). The 4.3 Check now says that the realizations of the binomial data
  are exactly `c C(n, k)` (proof in the Check; `notes/realize_binomial.py`: nullspace of
  dimension 1 on `n ≤ 6`, `|k| ≤ 9`). Mathlib `IsRelPrime` added to *Needs*, the contract and the
  `#check` list.
- **C01.** Fixed (`β = α + h`).
- **C02.** Fixed ("in characteristic `0`").
- **C03.** Fixed: "at all large `k`" added to the first claim; the second (antidifferences agree up
  to a constant) dropped from the Summary.
- **C04.** Fixed: "as in … 6.4" dropped.
- **C05.** Fixed: the module docstring lists all prose-only claims, one clause each (also the new
  finiteness remark of 4.2 and the Summary form `z = y t`).
- **C06.** Fixed: `hF : F.poly ≠ 0` dropped from `exists_annihilator` and
  `exists_telescoper_of_annihilator`; the `P = 0` case is in their routes (`c₀₀ = 1`;
  `a = (1)`, `R = 0`). Verified: for `P = 0` every `shiftRatio` is `0 / 0 * … = 0`.
- **C07.** Fixed: *Needs* of 2.3, 3.2, 3.3 carry the Mathlib lemmas; 5.5 needs 4.3, 5.3, 5.4 (for
  the paragraph after it), 6.1 needs 5.3, 6.2 needs 5.5; `LinearMap.pi` moved to a "Linear
  algebra" bullet of the contract. No layer cycle (5.5 → Layer 4 and Layer 5 only).
- **N01.** Fixed: 1.4, 4.1, 4.3, 3.5 and 6.2 Checks split to one fact per bullet.
- **N02.** Fixed: the random samples replaced by explicit instances (2.1: `X³ + 2X² + 5`, `r = 3`,
  and `f = 7`; 3.5: one Case 1 and two Case 2 instances). Numbers in `notes/prereview_fix.py`.
- **N03.** Fixed: `G(n, 0) = 0` and `G(n, k) = −C(n, k − 1)/2^{n+1}` for `k ≥ 1`.
- **N04.** Fixed: `IsGosperForm` has a positive Check and two negative controls (shift-coprimality,
  failing at `h = 2` and `h = 3`, not only `h = 3`; and `c ≠ 0`); `IsHypergeometricTerm₂` has three
  Checks with a negative control; `RatFunc₂.polyShift` has four, with a direction control.
- **N05.** Fixed: the SFGH contract section removed (SFGH stays in Scope and Downstream); body.md
  heading renamed "Roadmaps on main named in the README".
- **Question 1 (`nextCoeff`).** Adopted: the 2.1 lemma is now `Polynomial.nextCoeff_comp_X_add_C`
  (true for constants, both sides `0`), and Case 2 and `gosperDegreeBound` use
  `nextCoeff a`, `nextCoeff (b(X − 1))`. In Case 2 (`deg a = deg b`) this agrees with the old
  coefficients except at `deg a = 0`, where both give `B − A = 0`; outside Case 2 any `d₀` keeps
  the bound valid because Case 1 gives `deg x ≤ deg c`.
- **Question 2 (HadamardProductsAndDFiniteSeries).** Left to the owner: depends on filing order.
- Compile: 49 `sorry` warnings and nothing else; lines ≤ 100; README code spans present in
  `Suggested.lean`.
