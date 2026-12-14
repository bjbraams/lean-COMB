Second pre-review (independent, bot format) of the draft
`~/lean-COMB/Roadmaps/HypergeometricTermsAndCreativeTelescoping/` (README.md 901 lines,
Suggested.lean 654 lines, body.md), 2026-12-06. My findings were formed before I read
`prereview.md`. The first-round items are checked at the end.

Verdict: APPROVE (no P1 or P2; four small corrections and four format notes)

**Summary.** The strengthened `HasShiftQuotients` is consistent with everything that consumes it,
and the claims made about it hold in characteristic `0`. I checked `C(n, k)` against it by hand
and on `n < 12`, `−6 ≤ k < 16`. Its reduced representations are `P₁ = n + 1`,
`Q₁ = n − k + 1`, `P₂ = n − k`, `Q₂ = k + 1`: each pair is non-associate linear, hence relatively
prime. Both cleared relations hold at every point of `ℕ × ℤ`, including the boundary points
`k = −1`, `k = n`, `k = n + 1`, where one side has a zero factor and the other a zero value. So
`C(n, k)` is a bivariate hypergeometric term on the stated domain. The consumers do not use
reducedness:
- `compat` uses only the four denominators and the density hypothesis (the proof is unchanged).
- `exists_telescoping` uses only `D = V · V(n, k + 1) · Q₂ · ∏_{i<J} Q₁(n + i, k)`.
- "Realizes" can always be met, because every element of `RatFunc₂ K` has a reduced
  representation in the UFD `MvPolynomial (Fin 2) K`. For `u = 0`, `Q₁` is a unit and the
  relation forces `F(n + 1, ·) = 0`, which is right.

The non-example `[n = 0](k! + 1)` is correct: `n` divides both `P₂` and `Q₂`. Its acceptance
without `IsRelPrime` is also correct. The `nextCoeff` change to Case 2 and to
`gosperDegreeBound` matches PWZ (5.4.1)–(5.4.3), p. 87, including the case `deg a = 0`, where
PWZ's coefficient `C₀(λd + A − B)` needs `A = B = 0`, which is exactly `nextCoeff` of a
constant. The file compiles at the pins with 49 `sorry` warnings and nothing else. Every
first-round item is fixed.

## Findings

None at P1 or P2.

## Small corrections (non-blocking)

1. **C01** The finiteness claim of 4.2 holds only in characteristic `0`, and the Conventions'
   reason for putting `[CharZero K]` on `HasShiftQuotients` still argues in one variable.
   README:496–498 reads "two relatively prime polynomials in two variables have finitely many
   common zeros, so the cleared relations constrain `F` at all but finitely many points". The
   second half needs the map `ℕ × ℤ → K²` to be injective. In characteristic `ℓ`,
   `P₁ = P₂ = n^ℓ − n` and `Q₁ = Q₂ = k^ℓ − k` are relatively prime: they factor into the
   distinct linear factors `n − a` and `k − b` with `a, b ∈ 𝔽_ℓ`. Both vanish at every point of
   `ℕ × ℤ`, so every `F` satisfies `HasShiftQuotients F 1 1`. The `CharZero` hypothesis is
   therefore still needed, but Conventions (README:64–65) and the module docstring
   (Suggested.lean:46–48) justify it only by "`X^ℓ − X` vanishes at every natural number". That
   no longer suffices once `IsRelPrime` is required, because `P = Q = X^ℓ − X` is not
   relatively prime. Fix: add "(in characteristic `0`, where distinct lattice points are
   distinct points of `K²`)" in 4.2, and add the pair above as the negative control for
   `[CharZero K]` among the 4.2 Checks.

2. **C02** The finiteness statement is a target without a route. The module docstring
   (Suggested.lean:38–39) lists "the finiteness of the points where reduced shift quotients do
   not constrain `F` (a resultant argument)" among the README's prose targets. In the README it
   is a clause inside the definition bullet of 4.2, with no route and no headline of its own. The
   standing rule asks that adaptations carry a route. Fix: make it its own bullet in 4.2 with the
   route. For example: view `P`, `Q` in `K[n][k]`; if both have positive `k`-degree, Gauss's lemma
   makes `Res_k(P, Q) ∈ K[n]` nonzero, which bounds `n`, and for each such `n` the univariate
   `P(n, ·)`, `Q(n, ·)` are not both zero. The case of `k`-degree `0` is direct. Or, if you do not
   want it as a target, drop it from the docstring list and call it a remark.

3. **C03** The 4.2 locator says only "in cleared form", but the definition departs from
   Kauers–Paule p. 93 in two more ways. Kauers–Paule work on `n, k ∈ ℕ` (p. 93: "for all
   `n, k ∈ ℕ` where `u(n, k)` and `v(n, k)` are defined"), and the definition here uses
   `ℕ × ℤ`. The README states that the zero-curve forcing goes beyond them (README:498–499), and
   the `ℤ` domain is in Conventions, but the bullet should say "adapted from Kauers–Paule, p. 93"
   (cleared, reduced, `k ∈ ℤ`), so that the locator does not read as a restatement. The same
   applies to the docstring of `HasShiftQuotients` (Suggested.lean:423).

4. **C04** The Summary's first sentence (README:3–5) says that `t(k + 1)/t(k)` "is the rational
   function `q/p`". By the README's own Conventions (README:72–73) this holds only where
   `p(k) t(k) ≠ 0`. Add "wherever `p(k) t(k) ≠ 0`" or "for large `k`, when `t` is eventually
   nonzero".

## Format notes (non-blocking)

1. **N01** Several owned definitions still have fewer than three Checks, or no negative control:
   - `ProperHypergeometricTerm.linearForm` has no explicit Check.
   - `evalNK` has one.
   - `RatFunc₂.polyN` has one, with a control.
   - `nWeight` and `kWeight` share one, with a control.
   - `IsGosperPetkovsekForm` has two: Example 5.3.2, and the `k = 4` member of the p. 86 family.
   - `gosperDegreeBound` has two, and neither is a negative control for its sign convention.
     Flipping `B − A` to `A − B` changes neither Example 5.4.1 nor the Case 2 second-alternative
     instance, since both bounds stay `1`.

   A control that separates the conventions (recomputed): `a = X`, `b = X + 3`,
   `x = X² + X + 1` give `gosperOp a b x = −2`. Here `A = 0`, `B = nextCoeff (X + 2) = 2` and
   `d₀ = 2`, so the bound `max(0 + 1, 2) = 2` is attained by `x`. With `A − B` the bound would
   be `1 < deg x`. Also, the kernel of `gosperOp X (X + 3)` is spanned by `X(X + 1)`.

2. **N02** The 2.1 lemma `nextCoeff_comp_X_add_C` has no negative control. The `f = 7` bullet
   (README:247–248) shows that `coeff (d − 1)` gives the same value, so it does not separate any
   convention. The explicit instance would work as one if phrased that way: with `(d − 1) r` in
   place of `d r`, the coefficient would be `2 + 2·3 = 8 ≠ 11`.

3. **N03** Several Check bullets still carry more than one fact:
   - the first 4.2 Check (README:508–511: the relations, compatibility, and density of the
     nonzero values);
   - the second 1.1 Check (`k!` and `C(n, k)`);
   - the 3.4 Example 5.2.1 bullet (the Gosper form, the solution, `z(0..3)`, and the identity
     for `k < 12`).

   Split them.

4. **N04** Suggested.lean:322–326: the docstring of `gosperDegreeBound` breaks after "and `0`
   otherwise" with a short line. Reflow it.

## Questions for the author

- 4.2 makes a realizing `F` vanish wherever `Q₁ = 0 ≠ P₁`. For data with a numerator factorial
  whose argument becomes negative inside the domain, for example `num = (−1, 1, 0)`, that is
  `(k − n)!`, the realizations are forced to vanish at `k = n`. So the truncation
  `[k ≥ n](k − n)!` does not realize the data. Kauers–Paule's definition rejects it as well (the
  `v`-relation at `k = n − 1`), so this is not a regression. Would you like a sentence in 4.3
  saying that a realization is determined by the relations and need not be the naive function
  built from factorials?

## Source issues

None new. Kauers–Paule p. 93 (PDF p. 101) was reread for the bivariate definition: it gives
"for all `n, k ∈ ℕ` where `u(n, k)` and `v(n, k)` are defined", the compatibility in the form
`u(x, y + 1)/u(x, y) = v(x + 1, y)/v(x, y)`, which cross-multiplies to the README's identity, and
`1/(n² + k² + 1)` on p. 94. PWZ pp. 87–88 (PDF pp. 102–103) were reread for Case 1, Case 2,
(5.4.1)–(5.4.3), Example 5.4.1 and Step 3.1. They match the README.

## First-round items (from `prereview.md` and its Response)

- F01: fixed. `IsRelPrime P₁ Q₁ ∧ IsRelPrime P₂ Q₂` (Suggested.lean:427). The two non-example
  Checks are correct. The 4.3 Check "exactly the multiples `c C(n, k)`" is correct, and I
  rederived it: the relation at `k = −1` gives `F(n, −1) = 0`; the downward recursion uses
  `n − k > 0`; the upward recursion gives `C(n, k) F(n, 0)`; and the first relation at `k = 0`
  gives `F(n + 1, 0) = F(n, 0)`. `notes/realize_binomial.out` confirms it (nullspace of
  dimension 1). See C01–C03 for the remaining wording.
- C01: fixed (README:232, `β = α + h`). C02: fixed (README:168). C03: fixed (README:9, "at all
  large `k`"; the second claim is gone). C04: fixed (6.2 no longer cites SFGH 6.4 as an example).
  C05: fixed (Suggested.lean:27–41). C06: fixed (no `hF` in `exists_annihilator` or
  `exists_telescoper_of_annihilator`; the routes treat `P = 0`). C07: fixed (the *Needs* lines
  agree with the contract; 5.5 needs 4.3, 5.3, 5.4; 6.1 needs 5.3, 5.4; 6.2 needs 5.5;
  `LinearMap.pi` sits under "Linear algebra").
- N01: mostly fixed, with residual bullets in N03. N02: fixed (explicit instances). N03: fixed
  (README:725–726). N04: fixed for the three definitions it named; others remain (N01 above).
  N05: fixed.
- Question 1 (`nextCoeff`): adopted, and correct (see the Summary). The bound remains valid: in
  Case 1, `deg x ≤ deg c`; in Case 2a, `deg x ≤ deg c + 1`; in Case 2b, `deg x = d₀`, which is
  unique in characteristic `0` because `λ ≠ 0`. `Nat.find` therefore picks the right `d₀`.

<details><summary>What was checked</summary>

- Compilation: `scratch_comb/compile.sh` on a copy
  (`scratch_comb/work/prereview/HypergeometricTermsAndCreativeTelescoping2/S.lean`) gives 49
  `sorry` warnings, no errors, and only `#check` output otherwise. There are 21 owned
  definitions and one proved helper, which matches body.md. Lines are at most 100 characters,
  and no line has an odd number of backticks. Every Lean-like README code span occurs in
  Suggested.lean, possibly inside a namespace.
- `HasShiftQuotients` and its consumers: `C(n, k)` relations (script `c1.py`, `n < 12`,
  `−6 ≤ k < 16`); the proofs of `compat` and `exists_telescoping` under the new definition; the
  `F = 0` control of `compat` (`u = k`: `P₁ = k`, `Q₁ = 1`, relatively prime); the
  non-example's growth argument; `IsRelPrime` for `1/(n² + k² + 1)` (two distinct irreducible
  quadrics); the binomial `shiftRatio` computed from `factorialRatio` (`ρ(0, 1)` uses
  `factorialRatio (n − k) (−1) = 1/(n − k)`); the characteristic-`ℓ` witness of C01; realizations
  of the data `(n − k)!`, `k C(n, k)`, `C(n + k, k)` and `C(k, n)`.
- Gosper Layer 3 with `nextCoeff`: Case 1 and Case 2 by expansion over every field, including
  `a = b = 0`, `deg a = 0` with `d = 0` and with `d ≥ 1`, and `d = ℓ` in characteristic `ℓ`; the
  bound; `finrank_ker_gosperOp_le_one`; the decision-theorem route (`a = 0` forces `q = 0`); the
  3.5 Check identities, recomputed by hand; the proposed control of N01 (sympy).
- Recomputed in `c1.py`: the 5.4 corrected `G = C(n, k − 1)` on `n < 10`, `−4 ≤ k < 14`; the
  junk-value failure set, exactly `{k = n, n + 1}` for `n < 8`; the Vandermonde certificate on
  `n < 12`; Franel `1, 2, 10, 56, 346, 2252` and the order-2 recurrence for `n ≤ 12`. By hand:
  the 1.4 Checks `p = X, q = 1` and `p = X − 2, q = X − 1`; the 1.2 `k! + 1` argument; the
  `m = 1/2` sum `35/128`; the binomial `ρ(1, 0)`, `ρ(0, 1)`.
- Statements reread for degenerate cases: 1.2 `inv` and `comp_mul_add` (`u = 0`); 3.1
  `IsGosperSummable.isHypergeometricTerm` (the relation `p(X + 1)(q − p)p` against
  `(q − p)(X + 1) q p`); 5.2 with `z = 0`; 6.1 division by `a₁`; 6.2 and 6.3 telescoping.
- Owners: main and `open-prs.tsv`, searched by keyword (hypergeom, Gosper, Zeilberger, telescop,
  WZ, recurren, holonom, D-finite, P-recurs, summation). Nothing relevant is new.
- body.md: counts, the pins, "Roadmaps on main named in the README", the description of the
  bivariate definition ("cleared form with reduced representations"), and `nextCoeff` in the
  Mathlib list. All are in step with the head.

**Not verified in this round.** The locators other than KP pp. 93–94 and PWZ pp. 87–88. The
first round read them all, and none of them changed.

</details>

## Response to second pre-review

All items verified; numbers recomputed in `notes/prereview2_fix.py` (output
`notes/prereview2_fix.out`).

- C01: fixed. 4.2 now says "in characteristic `0`, where distinct lattice points are distinct
  points of `K²`". Conventions and the module docstring add the relatively prime witness
  `n^ℓ − n`, `k^ℓ − k` for the bivariate predicates, and it is a 4.2 Check (negative control for
  `[CharZero K]`). Correction to the review's witness: the shift quotients it yields are
  `u = v = (n^ℓ − n)/(k^ℓ − k)`, not `1, 1` (`u = P₁/Q₁`); the Check states that.
- C02: fixed by the second option. The finiteness claim is dropped from the docstring's list of
  prose targets; in 4.2 it is a remark, marked as not a target, qualified by characteristic `0`.
- C03: fixed. README 4.2 and the `HasShiftQuotients` docstring say "adapted from Kauers–Paule,
  p. 93" (cleared, reduced, `k ∈ ℤ`).
- C04: fixed ("wherever `p(k) t(k) ≠ 0`" in the Summary).
- N01: fixed. Added Checks: `linearForm` (3, with a control for the entry order), `evalNK`
  (now 3, with a coordinate-order control), `polyN` (now 3 bullets after the existing one),
  `nWeight` and `kWeight` (separate bullets; `nWeight` control `n!/(k − n)!`, signed sum `0`;
  data without factorials), `IsGosperPetkovsekForm` (`k!` form and a non-monic `c = 2` control),
  `gosperDegreeBound` (the review's `a = X`, `b = X + 3`, `x = X² + X + 1` instance, the `A − B`
  control and the kernel `X(X + 1)`), all recomputed.
- N02: fixed (`(d − 1) r` gives `8 ≠ 11`, as its own control bullet).
- N03: fixed (4.2 first Check, 1.1 second Check and the 3.4 Example 5.2.1 bullet split; the 5.1
  Pascal/weights bullet split as well).
- N04: fixed (docstring reflowed).
- Question (sentence in 4.3 that a realization is fixed by the relations and need not be the
  naive factorial function): left to the owner; draft unchanged.

Compile: 49 `sorry` warnings, nothing else; lines ≤ 100; README code spans checked against
`Suggested.lean`. body.md unchanged (counts and suppliers are unaffected).
