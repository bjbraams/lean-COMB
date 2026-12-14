# Pre-review: StirlingLahAndBellNumbers (draft retargeted to Mathlib 1b1ccf4 / Tau Ceti 2fd255d)

## Verdict

CHANGES NEEDED (two P2 items, no P1).

## Summary

`Suggested.lean` compiles at the pins with 50 `sorry` warnings and nothing else (autoImplicit off).
Every Lean-named statement was checked at small cases in python (exact arithmetic, sympy, brute
force over permutations). All are true, including `n = 0`, `k = 0`, `k > n`, `m = 0` in Touchard,
`r = 0` and `r < 0` in Dobiński, and `n = m = 0` in the Eulerian relation. No junk-value problems
were found. Every locator checked against the PDFs (Comtet V Ex. 11 and III Ex. 2 also on the page
image) matches its number, printed page and content.

On the two questions in the brief:
- `X_pow_eq_sum_stirlingSecond_mul_descPochhammer` (falling) keeps its Lean name. Mathlib at
  1b1ccf4 has only the evaluation at natural numbers, `Nat.pow_eq_sum_stirlingSecond_mul_descFactorial`.
  `grep stirlingSecond` over Mathlib finds only `Combinatorics/Enumerative/Stirling.lean` and
  `Analysis/SpecificLimits/Normed.lean`, and no polynomial or descPochhammer form. Tau Ceti at
  2fd255d has only the Mahler-basis form on `ℤ_p` (see C02). Lifting the evaluation to a polynomial
  identity over every ring needs four lemmas and a passage through `ℤ`: the ℕ lemma,
  `descPochhammer_eval_eq_descFactorial`, `Polynomial.eq_of_infinite_eval_eq` and
  `descPochhammer_map`. Four routes (1.4, 2.1, 4.5, 6.3) consume it. Say so in the README (C01).
- `X_pow_eq_sum_stirlingSecond_mul_ascPochhammer` (rising) is the falling identity with `x`
  negated, a one-step corollary of the falling headline. Under the lesson it should be a prose
  corollary (F01).

## Findings

### F01 (P2) The rising-factorial expansion of 1.3 is a one-step corollary of the falling one

README 1.3 (lines 139–140, route 149–153) and Suggested.lean 185–191 give
`X_pow_eq_sum_stirlingSecond_mul_ascPochhammer` a Lean name. Its own route is the first headline
plus `ascPochhammer_eval_neg_eq_descPochhammer` with sign bookkeeping. GKP, p. 263, derives it the
same way: "converts (6.10) to (6.12) … if we negate x". The lesson in ROADMAP-LESSONS.md
("Ownership and overlap") says that a one-step corollary of another headline gets no Lean name.
Within this roadmap, no route or Lean statement consumes the rising expansion. Only "Downstream
consumers" names it. The lean-COMB proof at 8341dcc, `COMB/Stirling/Basic.lean:201`, is the
falling identity evaluated at `-X` plus a three-line helper. The draft already treats its sibling
cases this way: the evaluated forms of 1.3 and the bivariate generating functions of 4.1 are prose
corollaries.

`coeff_descPochhammer` is related to `coeff_ascPochhammer` in the same way (Stanley, p. 76:
"change x to −x"). It has standing of its own as the characterisation of the owned definition
`signedStirlingFirst`, and 1.4 and 5.3 consume it, so it should keep its name.

Smallest fix: turn the second bullet of 1.3 into a prose corollary after the first headline, with
the existing route: compose with `-X`, apply `ascPochhammer_eval_neg_eq_descPochhammer` over `R[X]`
at `-X` with `ascPochhammer_map` and `descPochhammer_map` along `C`, and note
`(-1)^(n-k) (-1)^k = (-1)^n` for `k ≤ n`. Then:
- delete the theorem;
- add a clause to the module docstring's prose list;
- in body.md, change the counts to 49 headlines and 49 `sorry`;
- in "Prior formalization", drop the claim that it carries the Lean name.

The alternative is to keep the name and state its standing in one sentence: no Mathlib lemma at
1b1ccf4 relates `(descPochhammer R k).comp (-X)` to `ascPochhammer R k`. If you take this route,
say so in the README. Do not leave it to notes.md.

### F02 (P2) Three route steps have no owner at the pins

1. **3.1, count (README 282–287).** The route moves to `Fin n` along `Fintype.equivFin`, claiming
   that "the number of cycles is invariant under relabelling, as for conjugation". Relabelling
   across two types is not conjugation. `Equiv.Perm.cycleType_conj`, `card_support_conj` and
   `Equiv.Perm.partition_eq_of_isConj` all live inside one type. Mathlib at 1b1ccf4 has no
   `permCongr` lemma for `cycleType`, `support` or `partition` (grep over `GroupTheory/Perm`).
   Fix: add an API bullet and theorem `Equiv.Perm.numCycles_permCongr`, stating
   `numCycles (e.permCongr σ) = numCycles σ` for `e : α ≃ β`. Or route through
   `Fintype.induction_empty_option`, which needs the same invariance, and say which step proves
   it.
2. **6.3, inverse matrices (README 641–645).** The route rests on "the uniqueness of coefficients
   (the rising factorials are monic of distinct degrees)". 1.4 owns uniqueness only for
   falling-factorial coordinates, and Mathlib at the pin has no linear-independence lemma for
   polynomials of distinct degrees that is cited or usable as is. `monic_ascPochhammer` is not in
   *Needs* either.
   Fix: compose the expansions in the other order. Expanding `X^(n↓)` in rising factorials and
   each `X^(k↑)` in falling factorials gives `X^(n↓) = ∑ₘ (∑ₖ (-1)^(n-k) L(n, k) L(k, m)) X^(m↓)`.
   `eq_sum_coeff_mul_stirlingSecond` (1.4) then gives the first relation, and `mul_eq_one_comm`
   gives the second. `mul_eq_one_comm` was checked: it compiles for `Matrix (Fin (N+1)) (Fin (N+1)) ℤ`
   through the instance in `Mathlib/Data/Matrix/Mul.lean:593`.
3. **4.2 (README 383–384).** The route needs "over a `ℚ`-algebra a series is determined by its
   derivative and constant coefficient", which is Mathlib `PowerSeries.derivative.ext`. That lemma
   needs `[HasUniqueDiv A]`, supplied for a `ℚ`-algebra by the lemma (not a global instance)
   `HasUniqueDiv.of_module_nnrat`. The route also uses `PowerSeries.derivative_pow`,
   `PowerSeries.derivative_log` (for `log (1 + X)`) and Tau Ceti `PowerSeries.logOf_one` (for
   `logOf (mk 1) = -logOf (1 - X)`). None of these four is in *Needs*, the supplier contracts or
   the `#check` list. Meanwhile `PowerSeries.derivative_subst` and `PowerSeries.logOf_eq_mk_iff`
   are listed but unused.
   Fix: add the six names to *Needs*, the contracts and the `#check` list, and drop or use the two
   unused ones.

## Small corrections

- **C01.** In 1.3, add one clause giving the falling identity's standing: "Mathlib has only the
  evaluation at natural numbers (`Nat.pow_eq_sum_stirlingSecond_mul_descFactorial`); the
  polynomial identity over every ring is not in Mathlib or Tau Ceti at the pins." This answers the
  first question the bot will ask, under the same lesson as F01.
- **C02.** Name the nearby pinned Tau Ceti result: `TauCeti.id_pow_eq_sum_stirlingSecond_smul_mahler`
  in `TauCeti/NumberTheory/Padics/MahlerBasis/Polynomial.lean` at 2fd255d. It states
  `x^k = ∑ₙ n! S(k, n) C(x, n)` as continuous maps `ℤ_p → ℤ_p`, and
  [PadicFunctionalAnalysis] on main cites it. It is the evaluated form of 1.3 in another setting,
  so the lesson that the same result in another form counts applies. Add it to "Nearby, not here",
  with a `#check` and a sentence saying that it does not give the polynomial identity over every
  ring.
- **C03.** `TauCeti.monic_descPochhammer` is in the 1.4 *Needs* and contracted as "used in 1.4",
  but no 1.4 route uses it, since the coordinate formula needs no monicity. Drop it, or point to
  the step that uses it.
- **C04.** 1.4, "Falling-factorial coordinates": "in particular the coordinates … are unique" is a
  conclusion attached to a Lean-named bullet but not a conjunct. It follows at once, because the
  right side depends only on `f`. Move it to a prose sentence after the bullet, or reword it as
  "so `c m` is determined by `f`".
- **C05.** 4.2 locator order: Charalambides Theorem 8.3, (8.16), p. 282 is the signed form
  (`log(1 + u)`), and Corollary 8.1, (8.18), p. 283 is the signless form. The README lists the
  unsigned identity first and cites them in the opposite order. Write "Corollary 8.1, (8.18),
  p. 283, for `[n k]`; Theorem 8.3, (8.16), p. 282, for `s(n, k)`".
- **C06.** The scope boundary sentence (README 741–742) puts "Worpitzky's identity" with the
  suppliers. The module docstring and 4.5 list the polynomial form as a prose target here. Write
  "Worpitzky's identity at natural arguments".
- **C07.** Prior formalization (README 841–846) omits two lean-COMB 8341dcc results that are
  present: `X_pow_eq_sum_stirlingSecond_mul_descPochhammer` (`COMB/Stirling/Basic.lean:179`) and
  the explicit formula `factorial_mul_stirlingSecond_eq_sum`. Add both. That file proves the
  falling form from post-pin Tau Ceti, which is fine for a source citation, but keep the README
  silent on it under the owner's rule.
- **C08.** Name alignment, at no cost: post-pin Tau Ceti uses `Nat.lah_succ_succ_mul_factorial`
  for the closed form, and body.md already lists it. Renaming `Nat.lah_mul_factorial` to that
  name avoids a later rename. The README must not give the reason.
- **C09.** `card_surjective` reads, by Mathlib convention, as "`card` is surjective" (compare
  `Cardinal.card_surjective` and `Ordinal.card_surjective`). Prefer
  `card_surjective_eq_factorial_mul_stirlingSecond`.

## Format notes

- **N01.** The 4.5 *Needs* line (README 442–445) is broken mid-list ("Mathlib" / `Nat.add_choose_eq`,
  / …) and ends with "; 1.4." after the Mathlib names. Reflow it, and put 1.3 and 1.4 together
  before "Mathlib". The Formal power series contract bullet (771–776) is also reflowed raggedly.
- **N02.** Comtet locators are inconsistent: 5.3 says "Chapter V, Supplement, Exercise 11", while
  the References and 6.3 ("Chapter III, Exercise 2(3)") omit "Supplement". Pick one form.
- **N03.** Aigner Exercise 2.41 (p. 76) asks the reader to derive the recurrence and does not
  print it. It is fine as a supporting locator after Charalambides (8.54). Aigner 2.41 also asks
  for "the Lah inversion formula" and could be added to the 6.3 inverse-relation locator.
- **N04.** The `egf` copy is "verbatim", but #3561 has `noncomputable def egf`, while the copy is
  `def egf` inside `noncomputable section`. The bodies are identical. Either drop "verbatim" or
  add `noncomputable`.
- **N05.** The README calls the open supplier "the roadmap on the exponential formula and labelled
  structures", while the `Suggested.lean` docstring (lines 70–71, 91) uses
  `ExponentialFormulaAndLabelledStructures 1.1` (plain text, not a code span). That is permitted,
  but use one form in both files.
- **N06.** body.md, "Suppliers / On main" lists Mathlib and Tau Ceti under "On main", which is a
  heading for roadmaps. Give them their own line.
- **N07.** body.md says Comtet's congruence "is read as `ϖ(pᵛ + h)`". The page image (p. 225)
  prints `ϖ(p^v + h) ≡ vϖ(h) + ϖ(h+1)` unambiguously, so write "prints".
- **N08.** Several API theorems compose two Mathlib lemmas, for example
  `Equiv.Perm.numCycles_eq_card_cycleType_add` (`parts_partition` plus `Multiset.card_add` and
  `card_replicate`). As API of an owned definition they are fine. If the bot objects, answer that
  they are the defining API of `numCycles` and are not headlines.

## Questions

1. `Nat.lah` duplicates the Lah numbers that SpecialFunctionsGamma 4.3 defines as `Complex.lah`.
   The README gives the reason in Scope (ℕ-valued, recurrence, counting), and the bridge headline
   joins the two. Expect the bot to ask why the roadmap does not consume `Complex.lah` directly.
   One sentence in 6.1 would pre-empt it: counting statements need `ℕ`, and the recurrence and
   closed form are proved here, not in SpecialFunctionsGamma.
2. Is `egf_sum_mul_pow_eq_exp` (4.1) at risk under the composition lesson? Its route is
   `PowerSeries.coeff_subst'`, `PowerSeries.coeff_exp` and the hypothesis, plus the order argument
   that kills the terms with `k > n`. I judge it to have standing, as a reusable interface that
   three prose corollaries consume, but have the one-line justification ready.

## Source issues

None found. All locators read are correct as cited, apart from the order noted in C05. The source
hypotheses are carried: Stanley 1.9.1(b) over a field is generalised with the remark, Comtet
5.4A [4d] and Mansour–Schork 3.20 for `n ≥ 1` are noted, and Comtet 5.2C for `k ≥ 1` covers the
stated `k = 0`, which is trivial.

## What was checked

- Compilation of `Suggested.lean` at the pins with `scratch_comb/compile.sh`: 50 `sorry`
  warnings, no other output. An elaboration copy with `pp.numericTypes true` and `#check` of 10
  headlines found no unwanted ℕ binders. ℕ subtraction appears only in harmless places
  (`2 ^ n - 1`, `card α - #support`, `card α - numCycles`, sign exponents).
- Every `#check` resolves at the pins. Every README Lean-like code span occurs in
  `Suggested.lean` (script). No code span is broken across lines, every line is at most 100
  characters, and `metadata.toml` holds only `topic`.
- Python (`scratch_comb/work/prereview/StirlingLahAndBellNumbers/check.py`): signed recurrence;
  `lah_succ_left`, `lah_one_right`, `lah_succ_self_left`, closed form and Stirling product for
  `n, k < 14`; both Lah inverse relations, both orthogonality relations and both binomial
  recurrences for `n, m < 14`; `S(n+1, 2)` and `[n+1, 2] = n! Hₙ`; Touchard for prime powers
  (`p ≤ 11`, `m < 4`, `n < 40`); coefficient and expansion identities of 1.2 and 1.3 for `n ≤ 8`
  (sympy); the Eulerian relation for `n ≤ 7` by brute force; the 4.3 ordinary generating function
  for `k ≤ 5`; the 4.2 and 6.4 exponential generating functions for `k ≤ 5` up to `X¹¹`; Lah
  totals; Bell values; `22e² = 162.5592341764743…`. All pass. All README Check values were
  recomputed by hand or script and agree.
- Locators were checked in pdftotext of GKP (+13), Stanley EC1 (+14), Charalambides (+17), Comtet
  (+10), Aigner (+10 at p. 76) and Mansour–Schork (+25). Each cited number was matched to its
  printed page and content. Comtet p. 156 and p. 225 were also checked on the page images, and
  Comtet p. 207 for Theorems 5.2B–D.
- Owners: main was searched for Stirling, Lah, Bell, Dobiński, Touchard, Eulerian and cycle
  counts. The only owners are ClassicalArithmeticCompletion 2.18/2.39 (copy and contract match its
  prose), SpecialFunctionsGamma 4.3 (`Complex.lah` verbatim) and PadicFunctionalAnalysis (C02).
  The open PRs were read through the API: #3561 at head 6386894 (sections 1.1, 2.1, 2.2 and 2.3
  match the README's descriptions; `egf` body identical), #3906 (no Stirling or Whitney content)
  and #3472 (Bell numbers only as a saddle-point Check). Tau Ceti at 2fd255d has no Stirling, Lah,
  Bell or Eulerian definitions; the post-pin names in body.md exist at 9704c2d.
- body.md: title line, counts (50/4/4), depends-on #3561 only, compile statement and supplier
  sections are consistent with the head. The counts change if F01 is applied.
- lean-COMB 8341dcc is on origin/main, all seven cited modules exist, the cited declarations
  exist, and the modules contain no `sorry`.

## Response to pre-review

- **F01** fixed: `X_pow_eq_sum_stirlingSecond_mul_ascPochhammer` deleted; the rising expansion is a
  prose corollary in 1.3 with the route (compose with `-X`, `ascPochhammer_eval_neg_eq_descPochhammer`
  with the two `map` lemmas, sign bookkeeping), a clause in the module docstring, its Mathlib names
  moved to "for the prose corollaries". Prior formalization still lists the lean-COMB name (it is
  lean-COMB's declaration, not a claim about this roadmap).
- **F02.1** fixed: API bullet and theorem `Equiv.Perm.numCycles_permCongr` (verified: no
  `permCongr` lemma for `cycleType`, `support` or `partition` in `GroupTheory/Perm` at 1b1ccf4);
  route via the cycle induction of `Equiv.Perm.cycleType_extendDomain`; count route uses it.
- **F02.2** fixed: 6.3 route reordered as proposed (`X^(n↓)` through rising into falling factorials,
  `eq_sum_coeff_mul_stirlingSecond`, then `mul_eq_one_comm`).
- **F02.3** fixed, with a simpler route: `logOf_eq_mk_iff` at `s = 1` (since `mk 1 · mk 1 =
  d/dX (mk 1)`) gives the coefficients of `G` directly, so `logOf_mul`, `logOf_one_sub_C_mul_X`
  and `logOf_one` are not needed; added `derivative_log`, `derivative_pow`, `derivative.ext`,
  `HasUniqueDiv.of_module_rat` (the `ℚ`-module form, which is what a `ℚ`-algebra gives directly);
  dropped `derivative_subst`, `logOf_mul`, `logOf_one_sub_C_mul_X`.
- **C01** fixed (standing sentence after the 1.3 headline). **C02** fixed (Nearby, not here, with
  `#check` and import; overlay built). **C03** fixed differently: `TauCeti.monic_descPochhammer`
  is in fact used by the 5.3 route (`X^(p↓) - (X^p - X)` has degree `< p`), so it moved from 1.4
  to 5.3, with the step named. **C04**–**C07** fixed. **C08** fixed (`Nat.lah_succ_succ_mul_factorial`,
  no reason given in the README). **C09** fixed
  (`card_surjective_eq_factorial_mul_stirlingSecond`).
- **N01**–**N07** fixed (N02: "Supplement" dropped everywhere; N03: Aigner 2.41, p. 76, read and
  added to 6.3; N04: `noncomputable def egf`; N05: prose form in both files). **N08**: no change.
- **Question 1** answered by a sentence in 6.1. **Question 2**: no change (standing kept).
- Compile: 50 `sorry` warnings (one theorem removed, one added), nothing else.
