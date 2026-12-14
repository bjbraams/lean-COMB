# Second pre-review: StirlingLahAndBellNumbers (after the fixes to the first pre-review)

## Verdict

CHANGES NEEDED (one P2, no P1).

## Summary

`Suggested.lean` compiles at Mathlib 1b1ccf4 and Tau Ceti 2fd255d with exactly 50 `sorry`
warnings and nothing else (autoImplicit off). It has 50 theorems, each ending in `sorry`, which
matches body.md ("50 Lean-named headline theorems … 50 `sorry` declarations"; 4 owned definitions,
4 local copies). The new or changed material was checked as follows:
- the rising-factorial prose route in 1.3;
- `Equiv.Perm.numCycles_permCongr`;
- the reordered 6.3 route;
- the 4.2 route through `PowerSeries.logOf_eq_mk_iff`, whose statement at 2fd255d was read;
- the Mahler-basis `#check` and its import;
- the renamed lemmas;
- the 6.1 sentence about SpecialFunctionsGamma 4.3, against upstream/main b29df74.

All statements are still true at small cases. One P2 remains: the new ownership sentence for
`numCycles_permCongr` makes a false claim about Mathlib, and its route ignores the Mathlib lemma
that gives the cycle type of `e.permCongr σ` in three lines.

## Findings

### F01 (P2) 3.1, relabelling: the stated reason is false, and the route skips the Mathlib lemma that settles it

README 278–281 says: "Mathlib's invariance lemmas for the cycle type, the support and the
partition are stated within one type, so this transport is owned here". The route (294–297)
proves the cycle type of `e.permCongr σ` "by the cycle induction that proves Mathlib's
`Equiv.Perm.cycleType_extendDomain`".

`Equiv.Perm.cycleType_extendDomain` is itself a cross-type invariance lemma at 1b1ccf4:
`(g.extendDomain f).cycleType = g.cycleType` for `f : α ≃ Subtype p` with `p : β → Prop`
(`Mathlib/GroupTheory/Perm/Cycle/Type.lean:296`). Take `p = fun _ => True` and you get
`permCongr` directly. The following compiles at the pins (scratch `T1.lean`):

```lean
example {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β)
    (σ : Equiv.Perm α) : (e.permCongr σ).cycleType = σ.cycleType := by
  have h : e.permCongr σ =
      σ.extendDomain (e.trans (Equiv.subtypeUnivEquiv (fun _ => trivial)).symm) := by
    ext b
    simp [Equiv.Perm.extendDomain_apply_subtype, Equiv.permCongr_apply]
  rw [h, Equiv.Perm.cycleType_extendDomain]
```

So the claim that Mathlib's invariance lemmas live "within one type" is wrong. The route's "cycle
induction" re-proves what Mathlib already has. The bot checks such claims against Mathlib, and
the first pre-review's wording ("no `permCongr` lemma") is literally true but is not what the
README says.

The theorem keeps its standing: transport is the API of the owned `numCycles` that the count
consumes, and no lemma states it for `numCycles` or `partition`.

Smallest fix:
- Replace the ownership sentence with: "Mathlib gives the cycle type of the relabelled
  permutation through `Equiv.Perm.cycleType_extendDomain`; the statement for `numCycles` is owned
  here as API".
- Route: write `e.permCongr σ` as `σ.extendDomain` along `e` followed by
  `(Equiv.subtypeUnivEquiv _).symm`, then apply `Equiv.Perm.cycleType_extendDomain`. The support
  sizes agree by `Equiv.Perm.sum_cycleType` and the cardinalities by `Fintype.card_congr`.
  Conclude with `Equiv.Perm.numCycles_eq_card_cycleType_add`.
- Add `Equiv.subtypeUnivEquiv`, `Equiv.Perm.extendDomain_apply_subtype` and `Fintype.card_congr`
  to the 3.1 *Needs*, the permutations contract and the `#check` list.
- While editing that line, write the bare code span `permCongr` (README 296) as
  `Equiv.permCongr`. The bare name does not occur in `Suggested.lean` as written.

## Small corrections

- **C01.** 5.3 relies on Tau Ceti `TauCeti.monic_descPochhammer` ("over every ring"), but the
  step happens in `(ZMod p)[X]` with `p` prime, where Mathlib's own `monic_descPochhammer`
  (`[Nontrivial R] [NoZeroDivisors R]`, `Mathlib/RingTheory/Polynomial/Pochhammer.lean:280`)
  applies. The README defers to Mathlib, so cite Mathlib. The route also says "monic of degree
  `p`", but monicity does not give the degree, and the degree lemma is not named. Mathlib
  `descPochhammer_natDegree` (line 335, same hypotheses) supplies it. Fix: cite
  `monic_descPochhammer` and `descPochhammer_natDegree` (Mathlib) in the route, *Needs*,
  contracts and `#check`s. Then drop the Tau Ceti contract line for `TauCeti.monic_descPochhammer`
  (README 816, `Suggested.lean` 568) and its body.md mention. The import
  `TauCeti.RingTheory.Polynomial.Pochhammer` stays, for `TauCeti.sum_Ico_descPochhammer_eval`.
- **C02.** Ownership lists and the new 6.3 prose disagree. 6.3 (README 661–665) makes the Lah
  expansions, as polynomial identities over every commutative ring, a prose target owned here (a
  generalisation of SpecialFunctionsGamma 4.3, which is stated at points of `ℂ`). The same goes
  for the involution of `((-1)ⁿ L(n, k))`. Three places miss this:
  - The Layer 6 bullet of "Owned here" (737–739) omits both.
  - The SpecialFunctionsGamma bullet of "Consumed, not restated" (754–756) lists what is owned
    without them.
  - body.md says "nothing of 4.3 is restated".

  Add "the Lah expansions over every commutative ring and the Lah involution (prose)" to the
  Layer 6 owned bullet. Reword body.md as "4.3's expansions over `ℂ` are transported to every
  commutative ring as a prose corollary in 6.3; nothing of 4.3 is restated".
- **C03.** The 4.4 route uses `ascPochhammer_succ_right` (README 442), but the 4.4 *Needs*
  (433–435) does not list it. Add it.
- **C04.** 4.2 route (395–397): the step `mk 1 · mk 1 = mk (n ↦ n + 1)` is
  `PowerSeries.mk_one_pow_eq_mk_choose_add` at `d = 1` (already `#check`ed). The hypothesis
  `constantCoeff (mk 1) = 1` of `PowerSeries.logOf_eq_mk_iff` is immediate. Name the lemma and add
  it to the 4.2 *Needs*. The route itself is correct against the pinned statement:
  `logOf_eq_mk_iff (hf : constantCoeff f = 1) (s : ℕ → A) : f.logOf = mk (fun n => (n)⁻¹ • s n) ↔
  mk (fun n => s (n + 1)) * f = d⁄dX f`. At `f = mk 1`, `s = 1` the right side is
  `mk 1 · mk 1 = mk (n + 1) = d⁄dX (mk 1)`, and `derivative_mk_inv_smul` then gives `G' = mk 1`.

## Format notes

- **N01.** The 5.3 *Needs* is reflowed raggedly (README 548–551: `descPochhammer_mul`, sits alone
  on line 549), and so is the route at 562–564 ("by `descPochhammer_eval_eq_descFactorial` and" /
  `ZMod.pow_card`; …). This is the same defect as round-one N01, in another section. Reflow both.
- **N02.** Optional, for "Nearby, not here": two more roadmaps on main use these numbers in Checks
  or routes, and neither states a target here:
  - PadicDifferentialEquationsAndRigidCohomology RD.1.11, Checks, uses the Lah closed form for
    the Dwork exponential module.
  - ClassicalArithmeticCompletion uses `nʲ = ∑ k! S(j, k) C(n, k)` in a linear-recurrence route
    (README line 2282).

  One clause would pre-empt a "did you search" question.

## Questions

1. After C01, does anything in the README still consume a Tau Ceti Pochhammer lemma other than
   `TauCeti.sum_Ico_descPochhammer_eval` (2.3)? If not, the Tau Ceti contract list shrinks to
   four entries and the body.md list should follow.

## Source issues

None. The only locator change in this round was checked in the PDF: Aigner Exercise 2.41, printed
p. 76, "Derive the 2-term recurrence for the Lah numbers and the Lah inversion formula", is now
cited in 6.1 and 6.3. Exercise 2.46, p. 77, matches 6.2, including the example `L(3, 2) = 6`.

## Check of the first-round items

- **F01** (rising headline): fixed. The theorem is gone. The 1.3 prose route is correct: by
  `ascPochhammer_eval_neg_eq_descPochhammer` over `R[X]` at `-X`, with `ascPochhammer_map` and
  `descPochhammer_map` along `C`, `X^(k↑) = (-1)ᵏ (X^(k↓)).comp (-X)`, so
  `(X^(k↓)).comp (-X) = (-1)ᵏ X^(k↑)`, and the sign bookkeeping gives `(-1)^(n-k)`. The docstring
  clause is present.
- **F02.1** (relabelling): theorem added and stated correctly. The justification and route are
  inaccurate; see F01 above.
- **F02.2** (6.3 order): fixed. The route `X^(n↓) → rising → falling` with
  `eq_sum_coeff_mul_stirlingSecond` gives the first relation. The case `m > n` is trivial
  (`L(k, m) = 0`). `mul_eq_one_comm` gives the second relation through
  `IsDedekindFiniteMonoid (Matrix n n R)` for `IsStablyFiniteRing R`
  (`Mathlib/Data/Matrix/Mul.lean:1272`). The transport of SpecialFunctionsGamma 4.3 from points of
  `ℂ` to `ℤ[X]` via `Complex.lah_eq_natCast` and `Polynomial.eq_of_infinite_eval_eq` over `ℤ` is
  sound.
- **F02.3** (4.2 names): fixed. Every name resolves at the pins. `PowerSeries.logOf_eq_mk_iff` and
  `PowerSeries.derivative_mk_inv_smul` are in `TauCeti/RingTheory/PowerSeries/Log.lean:163,173` at
  2fd255d, in namespace `PowerSeries`, as the README writes them. `HasUniqueDiv.of_module_rat`
  takes `M` explicitly; it is a lemma, not an instance, and the README says so. The route was
  checked step by step: `(1 - X) F'ₖ₊₁ = Fₖ` from the recurrence, and
  `(Gᵏ⁺¹/(k+1)!)' = (Gᵏ/k!) · mk 1`.
- **C01**, **C02**: fixed. `TauCeti.id_pow_eq_sum_stirlingSecond_smul_mahler` exists at 2fd255d
  (`TauCeti/NumberTheory/Padics/MahlerBasis/Polynomial.lean:36`). The import compiles, and the
  `#check` prints `ContinuousMap.id ℤ_[p] ^ k = ∑ n ∈ range (k + 1), (n ! * S(k, n)) • mahler n`,
  which matches the README description.
- **C03**: moved to 5.3. See C01 above: Mathlib suffices there.
- **C04**–**C07**: fixed (README 184–185, 389–390, 773, 870–893).
- **C08**, **C09**: fixed (`Nat.lah_succ_succ_mul_factorial`,
  `card_surjective_eq_factorial_mul_stirlingSecond`). Both renamed names occur consistently in the
  README, `Suggested.lean` and the module docstring. `Nat.lah_succ_succ_mul_factorial` also exists
  post-pin at Tau Ceti 9704c2d, and the README does not mention it.
- **N01**–**N07**: fixed (no "Supplement" left; `noncomputable def egf`; body.md "prints"; Mathlib
  and Tau Ceti on their own line). See N01 above for the same raggedness in 5.3.
- **Question 1**: answered at README 610–614. The sentence is accurate against upstream/main
  b29df74: SpecialFunctionsGamma 4.3 defines `Complex.lah` by the division form (copy verbatim),
  states only the two expansions at points `x ∈ ℂ` (`ascPochhammer_eval_eq_sum_lah`,
  `descPochhammer_eval_eq_sum_lah`), and uses the recurrence `L(n + 1, k) = (n + k) L(n, k) +
  L(n, k − 1)` only in its route.

## What was checked

- Compilation with `scratch_comb/compile.sh`: 50 `sorry` warnings, no errors or other warnings.
  There are 50 `theorem`s and 50 lines ending in `sorry`, which agrees with body.md (50/4/4).
- Every `#check` resolves. The `#check` output was read for every name in the changed routes:
  - `logOf_eq_mk_iff`, `derivative_mk_inv_smul`, `PowerSeries.log`, `logOf`, `derivative_log`,
    `derivative_pow`, `derivative.ext`, `HasUniqueDiv.of_module_rat`;
  - `ascPochhammer_eval_neg_eq_descPochhammer`, `ascPochhammer_map`, `descPochhammer_map`,
    `descPochhammer_mul`;
  - `cycleType_extendDomain`, `Equiv.permCongr`, `parts_partition`, `sign_of_cycleType`;
  - `Multiset.prod_X_add_C_coeff`, `aeval_esymm_eq_multiset_esymm`,
    `TauCeti.mk_aeval_hsymm_eq_prod_mk_pow`;
  - `fwdDiff_iter_eq_sum_shift`, `fwdDiff_iter_choose_zero`, `mul_eq_one_comm`.
- Lean: the three-line `permCongr` cycle-type proof via `cycleType_extendDomain`
  (`scratch_comb/work/prereview/StirlingLahAndBellNumbers2/T1.lean`) compiles at the pins.
- Python (`.../StirlingLahAndBellNumbers2/chk.py`, exact arithmetic and brute force), all pass:
  - both orthogonality relations, both binomial recurrences, both Lah inverse relations, the
    Stirling product, `lah_succ_left`, the closed form, `lah_one_right` and `lah_succ_self_left`,
    for `n, m < 10`;
  - `S(n + 1, 2)` and `[n + 1, 2] = n! Hₙ`;
  - `e_j(0, …, n − 1) = [n, n − j]` for `n < 7`, and `h_n(1, …, k) = S(n + k, k)`;
  - Touchard for `p ≤ 7`, `m < 3`, `n < 20`;
  - by brute force for `n < 7`: the cycle counts of all permutations, the sign `(-1)^(n−c)`, and
    the Eulerian relation `m! S(n, m) = ∑ A(n, k) C(k, n − m)`;
  - surjection counts for `n, k < 5`.
- Form: no line over 100 characters, and no code span broken across a line. Every Lean-like
  README code span occurs in `Suggested.lean` except the bare `permCongr` (F01). `metadata.toml`
  is `topic` only. No status words or PR numbers in the README. No post-pin Tau Ceti name in the
  README.
- body.md:
  - The post-pin names under "Related Tau Ceti work after the pin" exist at 9704c2d (`git grep`).
  - Depends-on is #3561 only.
  - The compile statement and import list match the file.
- Owners: upstream/main (b29df74) was searched for Stirling/Lah/Bell/Dobiński/Touchard/cycle
  counts; no new owner was found (see N02 for two incidental uses). Open PRs in `open-prs.tsv`
  were scanned by title; no new one is relevant beyond #3561.

## Response to second pre-review

- **F01**: fixed, and taken one step further. The ownership sentence now reads that Mathlib gives
  the cycle type of the relabelled permutation through `Equiv.Perm.cycleType_extendDomain` and
  that the statement for `numCycles` is owned here as API. Since the lemma is then a short
  composition of Mathlib lemmas, `Suggested.lean` proves it (no `sorry`): the reviewer's
  `extendDomain` rewrite for the cycle type, `Equiv.Perm.sum_cycleType` for the support size,
  `Fintype.card_congr` for the cardinality and `Equiv.Perm.parts_partition` to conclude (it uses
  the definition directly, not the admitted `numCycles_eq_card_cycleType_add`, so it does not
  depend on `sorry`). The README calls it proved API, not a target (3.1 bullet, Scope), the route
  describes the proof, and `Equiv.subtypeUnivEquiv`, `Equiv.Perm.extendDomain_apply_subtype` and
  `Fintype.card_congr` are in the 3.1 *Needs*, the permutations contract and the `#check` list.
  The bare `permCongr` span is gone. body.md: 50 theorems, 49 `sorry` declarations.
- **C01**: fixed. 5.3 cites Mathlib `monic_descPochhammer` and `descPochhammer_natDegree` (both
  need `[Nontrivial R] [NoZeroDivisors R]`, true in `ZMod p` for `p` prime) in the route, *Needs*,
  the Mathlib contract and the `#check`s; the Tau Ceti contract line, `#check` and body.md mention
  of `TauCeti.monic_descPochhammer` are dropped. The Pochhammer import stays for
  `TauCeti.sum_Ico_descPochhammer_eval`.
- **C02**: fixed. The Layer 6 owned bullet and the SpecialFunctionsGamma "Consumed" bullet now
  list the Lah expansions over every commutative ring and the Lah involution (prose); body.md
  reworded as suggested.
- **C03**: fixed (`ascPochhammer_succ_right` added to the 4.4 *Needs*).
- **C04**: fixed (`PowerSeries.mk_one_pow_eq_mk_choose_add` at `d = 1` named in the 4.2 route and
  *Needs*; `constantCoeff (mk 1) = 1` stated).
- **N01**: fixed (5.3 *Needs* and route reflowed).
- **N02**: done. One sentence in "Nearby, not here" names
  PadicDifferentialEquationsAndRigidCohomology RD.1.11 (Lah closed form in Checks) and ClassicalArithmeticCompletion 2.2 (the expansion of
  `nʲ` in a route; the reviewer's line 2282 is in section 2.2), as prose without links to keep
  lines within 100 characters.
- **Question 1**: no. After C01 the only Tau Ceti Pochhammer lemma consumed is
  `TauCeti.sum_Ico_descPochhammer_eval` (2.3). The Tau Ceti contract list has four entries
  (`sum_Ico_descPochhammer_eval`, `mk_aeval_hsymm_eq_prod_mk_pow`, the Poisson factorial moments,
  the formal logarithm pair), and body.md follows.

Compile at the pins: 49 `sorry` warnings and nothing else; 50 theorems; no line over 100
characters; every Lean-like README code span occurs in `Suggested.lean`.
