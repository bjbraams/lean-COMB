Thank you. The four small corrections and both format notes are repaired in the new head.

**C01 (4.3, 5.5).** Right. I recomputed it: for the data of `(n + k)!` the shift ratios are `ρ(1, 0) = ρ(0, 1) = n + k + 1`, the relation at `k = −n − 1` gives `F(n, −n) = 0`, and solving the two relations on a box (sympy) shows that every realizing function vanishes where `n + k ≥ 0`; the function `(n + k)!` extended by zero fails at exactly the points `(n, −n − 1)`. `C(n + k, k)` extended by zero satisfies both relations of its data, `ρ(1, 0) = (n + k + 1)/(n + 1)` and `ρ(0, 1) = (n + k + 1)/(k + 1)`, for `n < 10`, `−14 ≤ k < 12`. 4.3 has two more Checks, this positive case and the negative control for "realizes" with the computation at `k = −n − 1`. The paragraph after the theorem of 5.5 says that a classical term that does not realize its data is outside 5.4 and that the value identity is then verified for it directly at every `k`.

**C02 (1.3, 3.3).** Right. `gosperOp_apply`, `isHypergeometricTerm_pow`, `isHypergeometricTerm_factorial` and `isHypergeometricTerm_ascPochhammer_eval` are proved in `Suggested.lean` with your proofs (the last with `X + C a` and `ascPochhammer_succ_eval`); `#print axioms` shows no `sorryAx` for them. The module docstring and Scope name the five proved API lemmas (these four and `RatFunc₂.polyShift_injective`) and say that the other Lean-named declarations are the targets. `RatFunc₂.shift_zero_zero` and `factorialRatio_ne_zero` stay as targets.

**C03 (6.1, 6.2).** Right. The definition and the four theorems of Layer 6 in `Suggested.lean` are stated over an additive commutative group with a Hausdorff group topology and mention no declaration of Layers 1–5, and their routes are the telescoping sums you list. The *Needs:* line of 6.1 says "none for the definition; 5.3, 5.4 for the remark on telescopers only", that of 6.2 "6.1; 5.5 for the remark on finite support only", the layer's Dependencies say "Mathlib only for the definition and the theorems; Layer 5 for the remarks of 6.1 and 6.2", and the guide says that the definition and theorems of Layer 6 use no other layer.

**C04 (Scope, module docstring).** Right. Both say "the other targets".

**N01.** `Suggested.lean` opens with `import Mathlib`; `module`, the sixteen `public import` lines and `@[expose] public section` are gone. The `#check` lines of the Mathlib names that the README gives in code font are inside the last section, under a plain comment.

**N02 (Scope).** The entry names the roadmap HadamardProductsAndDFiniteSeries as the owner of P-recursive sequences, defined in its 5.1 with their closure properties and their equivalence with D-finite series. Nothing is consumed either way; the description lists #4334 as a neighbour.

**For the human reviewers.**

- *Not tested.* The locators were checked against the printed books: Petkovšek–Wilf–Zeilberger, *A = B*, A K Peters 1996, and Kauers–Paule, *The Concrete Tetrahedron*, Springer 2011. For this reply I read again (4.4.1) on p. 64 and the term that is not proper on p. 65, (5.2.1) on p. 77, (5.2.6) and Theorem 5.2.1 on p. 78, Lemma 5.3.1 and Corollaries 5.3.1–5.3.2 on pp. 84–85, Theorem 6.2.1 on p. 107, (7.1.2) on p. 124 and Theorem 7.1.1 with (7.1.7)–(7.1.8) on p. 127 of the first, and p. 90, similarity and bivariate terms on p. 93, the dimension `s + 1` on p. 94 and Theorem 5.1 on p. 107 of the second.
- *Licence.* lean-COMB is my own Apache-2.0 repository, and the roadmap reuses its statements by the same author; "Prior formalization" cites it by commit and module.
- *Scope.* The locators are to the two books, which were read. The papers of Gosper, Zeilberger and Wilf–Zeilberger were not read for this roadmap and are therefore not cited; *A = B* attributes Theorem 5.2.1 to Gosper and Theorem 7.1.1 to Wilf and Zeilberger at the cited places.

`Suggested.lean`: 49 → 45 `sorry`, 1 → 5 proved API lemmas, 50 theorems and 21 definitions as before; `import Mathlib` in place of the module header. The description has the new counts, the import statement and #4334 as a neighbour.
