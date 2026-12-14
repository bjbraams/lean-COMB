<!-- Second independent pre-review, 2026-12-06, of the draft after the fixes for prereview.md (pins: Mathlib 1b1ccf4 / Tau Ceti 2fd255d) -->
Second pre-review (independent, adversarial) of `~/lean-COMB/Roadmaps/BellPolynomialsAndRiordanArrays/`

Verdict: CHANGES NEEDED (small; one round of edits, no statement is false)

**Summary.** Every first-round item I re-checked is fixed, with one partial exception (C06, see
C03 below). `Suggested.lean` compiles at the pins with exactly 44 `declaration uses sorry`
warnings and nothing else. The 23 proved API lemmas, and `riordanAction`, show no `sorryAx` under
`#print axioms`. The README's "proved API" tags match `Suggested.lean`, and 67 = 44 + 23 in body.md
is right. The rerouted backward direction of Rogers' theorem is correct: I checked it at small
cases over `ℤ`, including `a₀ = −1`. All new Checks recompute. What remains:
- The F01 cleanup of round 1 missed four more declarations that close in at most five lines. One
  of them, `toExpMatrix_one`, is the exponential twin of the proved `toMatrix_one`.
- One prose "target" of 3.1 restates FormalLagrangeInversion 4.3's own power corollary.
- A few small route and contract slips.

## Findings

1. **F01** (P2) Four more admitted declarations are proved API by the draft's own standard

   In a scratch copy at the pins
   (`scratch_comb/work/prereview/BellPolynomialsAndRiordanArrays2/P4.lean`), these proofs compile
   with no other change. They bring the file to 40 `sorry` warnings and no errors:
   - `riordanArray_eq_zero_of_lt` (Suggested.lean:109):
     `obtain ⟨g, rfl⟩ : X ∣ h := X_dvd_iff.mpr hh` and then
     `rw [riordanArray, mul_pow, mul_left_comm, coeff_X_pow_mul', if_neg (by omega)]`.
   - `RiordanGroup.d_inv_mul_subst` (243):
     `have := d_mul x⁻¹ x; rw [inv_mul_cancel, d_one] at this; exact this.symm`.
   - `RiordanGroup.toMatrix_inl` (312):
     `simp only [toMatrix, riordanArray, d_inl, h_inl, coeff_mul_X_pow']`.
   - `RiordanGroup.toExpMatrix_one` (650): `ext n k`, the same `simp only` as `toMatrix_one` with
     `expRiordanArray`, then `split_ifs`, and in the diagonal case
     `rw [div_self (by positivity), map_one, mul_one]`.

   The reviewer will see `toMatrix_one` tagged "proved API" (README:205) next to the admitted
   `toExpMatrix_one` (README:693), and `h_inv` proved next to the admitted `d_inv_mul_subst`
   (README:172). The family lesson treats such short compositions as proved API, not targets.

   Fix:
   - Paste the four proofs.
   - Tag them "proved API" in 1.1, 2.1, 2.3 and 6.3, and add 6.3 to the sentence at README:175.
   - Update the list in the module docstring.
   - Update body.md: "67 … 40 open targets (40 `sorry`) and 27 proved API lemmas", plus the
     compile paragraph.

   I also tried `constantCoeff_aSeries` but did not close it in a few lines, so it can stay a
   target.

2. **F02** (P2) The "entries of Lagrange arrays" prose target restates FormalLagrangeInversion 4.3

   README:294–296 claims, for `1 ≤ k ≤ n`, that `n [tⁿ] hᵏ = k [tⁿ⁻ᵏ] Aⁿ`. The module docstring
   (Suggested.lean:39–40) lists it among "the README's other targets … of the same standing".
   Scope (README:796–797) calls it "a prose corollary of 3.1 here". But the filed
   FormalLagrangeInversion 4.3 already states, as its own prose corollary, "for `1 ≤ k ≤ n`,
   `n [Xⁿ] fᵏ = k [Xⁿ⁻ᵏ] φⁿ`" for `f = lagrangeSolution φ`. That is the same identity with
   `f = h` and `φ = A`. By the family lesson, restating a sibling's result in another form counts
   as owning it.

   Fix:
   - Keep the sentence as a remark that names the owner, for example: "Since `h` is
     `lagrangeSolution A` (FormalLagrangeInversion 4.1, uniqueness, with the functional equation),
     the power corollary of FormalLagrangeInversion 4.3 gives the entries of the Lagrange array
     `(1, h)`."
   - Drop it from the docstring's list of targets.
   - Reword Scope:796–797 to "is FormalLagrangeInversion 4.3 read through 3.1 and is not
     restated".

   The identification `h = lagrangeSolution A` can stay as a remark. On the depends-on question
   the brief raised: #4333 is still justified after this change. The 5.4 prose target
   `B_{n,k}(1, 2, 9, 64, …) = (n choose k) k nⁿ⁻ᵏ⁻¹` really consumes FormalLagrangeInversion 7.2,
   and so does the remark. The two 3.1 uses alone would be decorative.

## Small corrections (non-blocking)

1. **C01** 3.1 route cites the wrong inverse lemma for the functional equation

   README:299–301: "`t A(h) = t · (h/t)(h̄(h)) = … = h` by associativity
   (`PowerSeries.subst_comp_subst_apply`) and `PowerSeries.subst_substInvOfIsUnit_right`." At the
   pin (Mathlib `Substitution.lean`), `subst_substInvOfIsUnit_right` is `P.subst P̄ = X`, that is
   `h(h̄) = t`. The step `h̄(h) = t` is `subst_substInvOfIsUnit_left`
   (`(P.substInvOfIsUnit _).subst P = X`). `_right` is the lemma for the next sentence, the
   reversion `A h̄ = h(h̄) = t`. Swap the citation and add `_right` to the reversion sentence. Both
   lemmas are already in 3.1's *Needs*.

2. **C02** The FormalLagrangeInversion 4.1 contract and body.md list an unused part

   README:894–895 and body.md ("4.1, the solution operator of `f = t φ(f)` with `[t¹] f = φ(0)`")
   list it, but no route or remark uses `[t¹] f = φ(0)`. `constantCoeff_aSeries` is proved from
   the definition of `aSeries`. Drop the clause, or say where it is used.

3. **C03** A docstring locator that the README does not cite remains (C06 of round 1, partly
   open)

   Suggested.lean:501 (`eval_partialBell_mul_pow`) cites "Charalambides, (11.4), p. 412, with `a`
   and `b` exchanged". The citation is correct: printed p. 412 has
   `B_{n,k}(abx₁, a²bx₂, …) = aⁿbᵏ B_{n,k}`. But README 4.3 (line 439–440) cites only Comtet,
   p. 135, and References lists only Definition 11.2, (11.2) on p. 412. Either add (11.4) to the
   README bullet and References, or drop it from the docstring.

4. **C04** 3.2 *Needs* misses the unit step

   The route uses "`a₀` is a unit, and so is `A = ∑ aⱼ tʲ`" (README:329–330), which is
   `PowerSeries.isUnit_iff_constantCoeff`, and the `HasSubst` of `h`. *Needs* (319–321) lists
   neither, though `isUnit_iff_constantCoeff` is in the contract. Add it.

5. **C05** The 3.2 route still names the open PR

   README:333–334: "This `h` is also the solution of `h = t A(h)` of FormalLagrangeInversion 4.1,
   which the route does not need." The sentence adds nothing to a Lean-named route, and it invites
   the question why FLI 4.1 is not in 3.2's *Needs*. The 3.1 remark already makes the point.
   Delete the sentence, or move it to the 3.1 remark.

## Format notes (non-blocking)

1. **N01** Several Checks bullets still hold more than one fact (N01 of round 1 was applied only
   to the listed bullets)
   - 2.1 bullet 1: the `h̄` expansion and the identity product.
   - 4.1 bullet 1: the table and two examples.
   - 5.4 bullet 2: five samples, `S(5, 2)`, `[5 2]`, `L(4, 2)`, idempotents and forests.
   - 6.3 last bullet: two columns, two egfs and the quotient.
   - 6.4 bullet 1: five arrays.

   Split them, or accept as scripted tables.

2. **N02** The output of `notes/check_n02.py` is not saved

   `notes/` has `checks.out` for `checks.py` only. The lesson is to save each script with its
   output. I ran it, and it prints the values the README states: Fibonacci `1, 1, 2, 3, 5, 8, 13`;
   `[t⁴]` `6` vs `5`; entry `(4, 1)` `0` vs `−24`; columns `2, 1, 0, …` and `0, 2, 6, 6, 0, …`;
   quotient `t + t²`. Add `notes/check_n02.out`.

3. **N03** For the 6.3 product negative control, only entry `(4, 1)` separates the orders

   The wrong-order product agrees with the right one at `(3, 1)` (both `−6`) and `(4, 2)` (both
   `12`). The README correctly states `(4, 1)`. A note "at `(3, 1)` and `(4, 2)` the two orders
   agree" would protect against a later edit picking another entry. Optional.

## Questions for the author

- After F02, would you rather drop the two 3.1 remarks altogether? The depends-on #4333 then rests
  on 5.4 alone, and that use is a real consumption.

## Source issues

- None new. Shapiro Theorem 4.1 (p. 70, PDF 88) assumes "a proper Riordan array" and `a₀ ≠ 0`. Its
  converse defines `h` as the solution of `h = t A(h)`. The roadmap's route builds `h` instead as
  the compositional inverse of `t A⁻¹`. The README says it uses Mathlib's inverse, and the two
  agree, so no "route differs" note is required beyond the present wording.

## Response check (first-round items)

- F01: 23 proved, no `sorryAx` (checked with `#print axioms` for all 23 and `riordanAction`). The
  tags in README 1.1, 2.1, 2.2, 2.3 and 6.1 match. The counts are right. Residue: F01 above.
- F02: the route is rewritten and correct. *Needs*, Layer 3 dependencies, contract and body.md are
  updated. Residue: C04 and C05.
- F03: no PR number in the README; the sentence is in body.md "Related work".
- C01, C02, C03, C04 and C05: fixed. C05 locators §3.3 p. 64 (Lie structure remark, "When K is R or
  C …") and Exercise 3.7 p. 66 (pseudo-involutions) were read on PDF pp. 83 and 85. C06: the three
  listed docstring locators were removed, but a fourth remains (C03 above).
- N01: the listed bullets are split; others remain (N01 above). N02: Checks added and correct.
  N03 and N04: done.

## What was checked

- **Compile.** `scratch_comb/compile.sh` on a copy: 44 `sorry` warnings, nothing else. `#print
  axioms` for the 23 proved lemmas and `riordanAction` shows `propext`, `Classical.choice` and
  `Quot.sound`, and no `sorryAx`. A copy with four more proofs (F01) compiles with 40.
- **Rogers 3.2 reroute.** The backward direction was built in `rogers.py` from the route
  (`h` = Newton-iterated inverse of `t/A`, `d` = column 0). The matrix generated by the recurrence
  equals `(d, h)` up to `n = 8`, with `h = t A(h)` and `h'(0) = a₀`, for:
  - `a = (−1, 2, 3)`, `d = 1 + 2t` over `ℤ`;
  - Pascal (`a = (1, 1)`);
  - Catalan (`a = 1, 1, …`).

  The Mathlib lemma directions (`subst_substInvOfIsUnit_left/_right`,
  `coeff_one_substInvOfIsUnit = hP'.unit⁻¹`) and Tau Ceti
  `eq_subst_substInvOfIsUnit_of_subst_eq` were read at the pins.
- **Checks recomputed** (`c1.py`, `check_n02.py`):
  - 1.2 negative control `3, 3, 2`;
  - `h̄` of `t + t²` and the inverse product equal to the identity up to `n = 4`;
  - 2.1 negative control `−1/2`;
  - Bell-subgroup closure;
  - Lagrange entries for three `A`, `1 ≤ k ≤ n ≤ 8`;
  - the `Z`-identity for `(2 + t − t², t + t²)`;
  - `t/log(1 + t)` to `t⁴`;
  - 5.2 `24` vs `36`;
  - two-point cumulants;
  - the dropped-`(k − 1)!` control `1, 1, 1, −1, −19`;
  - tree-function forests `48` and idempotents `24` at `(4, 2)`.
- **Suppliers.**
  - #3561 head 6386894 (unchanged): `egf` and `blockProductSum` verbatim, and 1.1, 1.2, 2.1 and
    2.2 statements as cited.
  - #3906 head ffbd870 (unchanged).
  - #4333 head 316d8b6 and #4336 head a96f487: their READMEs are identical to `dlmf`.
    FormalLagrangeInversion 4.1, 4.3 (with the power corollary) and 7.2 were read.
    StirlingLahAndBellNumbers 1.1, 1.4, 4.2, 6.1 and 6.4 exist with the cited content.
- **Sources.**
  - Shapiro §3.3 pp. 63–64, p. 64 remark, Ex. 3.7 p. 66, and Thm 4.1 p. 70 (hypotheses).
  - Comtet p. 135 ([3g]–[3i'], scaling) and Thm 3.7A [7e] p. 145.
  - Charalambides (11.4) p. 412.
  - Pitman (1.56) p. 29.
- **Form.** Lines ≤ 100; no broken code spans; no status words or PR numbers in the README; every
  README Lean-like code span occurs in `Suggested.lean`; `metadata.toml` holds only `topic`;
  body.md title line, depends-on block (#3561, #3906, #4333, #4336), counts and owned-definition
  list (15) are consistent with the head.

## Response to second pre-review

- **F01**: fixed. The four proofs from `P4.lean` are adopted; in `riordanArray_eq_zero_of_lt` the
  closing `if_neg (by omega)` (deprecated at the pin, so a non-`sorry` warning) is replaced by
  `split_ifs <;> first | omega | rfl`. `#print axioms` on all four shows no `sorryAx`. Tagged
  "proved API" in 1.1, 2.1, 2.3 and 6.3; 6.3 added to the sentence after 2.1; docstring list and
  body.md updated: 67 = 40 open targets (40 `sorry`) + 27 proved API.
- **F02**: fixed. The 3.1 "Corollaries in prose" are replaced by one remark (not a target) naming
  FormalLagrangeInversion 4.1 (uniqueness) and the power corollary of its 4.3. Dropped from the
  docstring's target list; FLI 4.1 and 4.3 removed from 3.1 *Needs*; Layer 3 dependencies, Scope,
  the contract and body.md say remark only. #4333 stays, for 7.2 in 5.4.
- **C01**: fixed (`_left` for `h̄(h) = t`, `_right` added to the reversion step).
- **C02**: fixed; the `[t¹] f = φ(0)` clause is dropped from the contract and body.md.
- **C03**: fixed by dropping the (11.4) locator from the docstring (not re-read by the author in
  this round), leaving Comtet p. 135 as in the README.
- **C04**: fixed; `PowerSeries.isUnit_iff_constantCoeff` and
  `PowerSeries.HasSubst.of_constantCoeff_zero'` added to 3.2 *Needs* and cited in the route.
- **C05**: fixed; the sentence is deleted (the 3.1 remark makes the point).
- **N01**: fixed; the five listed bullets are split, one fact per bullet.
- **N02**: fixed; `notes/check_n02.out` saved.
- **N03**: applied; the note that `(3, 1)` and `(4, 2)` agree in both orders is added.
- Question for the author (drop the 3.1 remark altogether): left to the owner; the remark is kept.

Compile at the pins: 40 `declaration uses sorry` warnings, nothing else.
