# Roadmap: The finite operator calculus

**Summary.** The finite operator calculus of Rota, Kahaner and Odlyzko studies the linear
operators on polynomials that commute with all shifts `Eᵃ p(x) = p(x + a)`. Over a commutative
`ℚ`-algebra `A` this roadmap proves the following.

- Every power series `f` acts on `A[x]` as `f(D) = ∑ₖ fₖ Dᵏ`, with `D` the derivative. The map
  `f ↦ f(D)` is an algebra isomorphism from `A⟦t⟧` onto the operators commuting with every shift,
  and also onto those commuting with `D`. Its inverse is the indicator
  `T ↦ ∑ₖ (T xᵏ)(0) tᵏ/k!`. The operator `f(D)` is invertible exactly when `f(0)` is a unit.
- A delta operator `Q` is a shift-invariant operator with `Q x` a unit constant; these are the
  `f(D)` with `f(0) = 0` and `f′(0)` a unit. Each has a unique basic sequence: `p₀ = 1`,
  `deg pₙ = n`, `pₙ(0) = 0` for `n ≥ 1` and `Q pₙ₊₁ = (n + 1) pₙ`. That of `f(D)` has
  generating function `e^{x f̄(t)}`, with `f̄` the compositional inverse. Basic sequences are of
  binomial type, and binomial type with `p₀ = 1` and a unit coefficient of `x` in `p₁`
  characterizes them. The falling factorials are basic for `E − I`, the rising factorials for
  `I − E⁻¹`, and the Touchard polynomials `∑ₖ S(n, k) xᵏ` for `log(I + D)`.
- Sheffer sequences for `Q` are the row polynomials of `g(t) e^{x f̄(t)}` with `g(0)` a unit,
  equivalently the `S⁻¹ pₙ` for an invertible shift-invariant `S`. They satisfy the Sheffer
  identity `sₙ(x + y) = ∑ₖ (n choose k) sₖ(x) pₙ₋ₖ(y)`. Appell sequences, `s′ₙ₊₁ = (n + 1) sₙ`,
  have the binomial form `sₙ(x) = ∑ₖ (n choose k) sₖ(0) xⁿ⁻ᵏ`.
- The expansion theorem writes every shift-invariant `T` as `∑ₖ (T pₖ)(0)/k! Qᵏ`. The Pincherle
  derivative `T′ = Tx − xT` sends `f(D)` to `f′(D)`. A delta operator is `Q = DP` with `P`
  invertible and shift-invariant, and the transfer formulas give `pₙ₊₁ = x P⁻⁽ⁿ⁺¹⁾ xⁿ`,
  `pₙ = Q′ P⁻⁽ⁿ⁺¹⁾ xⁿ` and `pₙ₊₁ = x (Q′)⁻¹ pₙ`. The Abel polynomials `x(x − nz)ⁿ⁻¹` are basic for
  `D Eᶻ`. Abel's identity `(x + y)ⁿ = ∑ₖ (n choose k) x(x − kz)ᵏ⁻¹ (y + kz)ⁿ⁻ᵏ` holds over every
  commutative ring.
- Umbral composition `xᵏ ↦ sₖ` is associative. On Sheffer polynomials it follows the product of
  the exponential Riordan group: `(d, h) ↦ d(t) e^{x h(t)}` is an injective homomorphism onto the
  Sheffer sequences. Binomial type corresponds to the Lagrange subgroup and Appell to the Appell
  subgroup. The connection constants between two basic sequences are the entries of the
  exponential Riordan array `[1, h(f̄)]`.

Neighbouring roadmaps: [SpecialFunctionsOrthogonalPolynomialsGeneral] 10.3, which owns the
action `derivativeAction` and the normalized Sheffer systems `IsSheffer` with their lowering
criterion; BellPolynomialsAndRiordanArrays, which owns the exponential Riordan group;
FormalLagrangeInversion, which owns Lagrange inversion; and StirlingLahAndBellNumbers, which owns
the signed Stirling and Lah numbers.

Layer guide. Layer 1 is the action of power series and the isomorphism theorem. Layer 2 computes
with the polynomials of `g(t) e^{x φ(t)}`. Layer 3 is delta operators, basic sequences and binomial
type. Layer 4 is Sheffer and Appell sequences. Layer 5 is the expansion theorem, the Pincherle
derivative, the transfer formulas and the Abel polynomials. Layer 6 is umbral composition, the
Sheffer group and connection constants.

## Conventions

- **Rings.** `A` is a commutative `ℚ`-algebra, `R` a commutative ring and `K` a field of
  characteristic `0`. Units replace nonzero constants throughout; each theorem is stated over the
  most general ring its route allows.
- **Operators.** Operators on `A[x]` are elements of `Module.End A A[X]`, whose product is
  composition. `D` is `Polynomial.derivative` and `Eᵃ` is `Polynomial.taylor a`, so
  `Eᵃ p = p(x + a)`. `x` also denotes multiplication by `x`, `LinearMap.mulLeft A X`.
- **Series.** Power series are Mathlib's `PowerSeries`, in the variable `t` in prose. `φ(ψ)` is
  `φ.subst ψ`, used only for `ψ(0) = 0`. For `f(0) = 0` and `f′(0)` a unit, `f̄` is
  `PowerSeries.substInvOfIsUnit f _`.
- **Generating functions.** As in [SpecialFunctionsOrthogonalPolynomialsGeneral] 10.3,
  exponential generating functions of polynomial sequences live in `PowerSeries A[X]`;
  `g(t) e^{x φ(t)}` is
  `PowerSeries.map C g * (PowerSeries.exp A[X]).subst (PowerSeries.C X * PowerSeries.map C φ)`.
- **Copies.** `derivativeAction` and `IsSheffer` are verbatim local copies of
  [SpecialFunctionsOrthogonalPolynomialsGeneral] 10.3. `expRiordanArray`, `riordanAction`,
  `RiordanGroup` with `RiordanGroup.d`, `RiordanGroup.h`, `RiordanGroup.toExpMatrix`,
  `RiordanGroup.appellSubgroup` and `RiordanGroup.lagrangeSubgroup` are verbatim local copies of
  BellPolynomialsAndRiordanArrays 2.1, 2.3, 6.1 and 6.3, in labelled sections of
  `Suggested.lean`.
- **Sheffer pairs.** `shefferPoly g φ` follows the row-polynomial convention: its generating
  function is `g(t) e^{x φ(t)}`, and its coefficients are the rows of the exponential Riordan
  array `[g, φ]`. Roman's "Sheffer for `(g, f)`" has generating function `g(f̄)⁻¹ e^{x f̄}`, so
  `shefferPoly g φ` is Roman's Sheffer sequence for `(1/g(φ̄), φ̄)` (Shapiro et al.,
  Theorem 6.12, p. 140). Roman locators marked "in Roman's convention" are read through this
  translation; in particular the pair of the inner sequence in Roman's umbral composition is the
  pair of the outer factor here.
- **Junk values.** `shefferPoly g φ` is defined for every pair. With `φ(0)` not nilpotent the
  substitution is Mathlib's junk value `0`, and `shefferPoly g φ n = 0` for every `n`; every
  theorem that needs `φ(0) = 0` says so.

## Layer 1: shift-invariant operators

### 1.1 The action of power series

*Needs:* Mathlib `Polynomial.lsum`, `Polynomial.lhom_ext'`, `Polynomial.derivative_mul`,
`Polynomial.iterate_derivative_X_pow_eq_smul`; [SpecialFunctionsOrthogonalPolynomialsGeneral]
10.3 (`derivativeAction`).

**Definition** (`derivativeActionₗ`): `f(D)` as an `R`-linear map, defined on `xⁿ` by
`derivativeAction f (xⁿ)` and extended linearly, over a commutative ring `R`.

- **Agreement** (`derivativeActionₗ_apply`): `derivativeActionₗ f p = derivativeAction f p` for
  every polynomial `p`.
- **Degree** (`natDegree_derivativeAction_le`): `deg f(D) p ≤ deg p`.
- **Values at zero** (`eval_zero_derivativeAction_X_pow`): `(f(D) xᵏ)(0) = k! fₖ`.
- **Algebra map** (`derivativeActionₗ_algebra`): `f ↦ f(D)` is additive, multiplicative and
  `R`-linear, with `1(D) = I` and `t(D) = D` (Roman, (2.2.2), p. 12, and (2.2.3), p. 13).
- **Leibniz rule** (`derivativeAction_X_mul`): `f(D)(x q) = x f(D) q + f′(D) q`.

*Proof route.* `derivativeAction f p = ∑ₖ fₖ Dᵏ p` for every bound past `deg p`, since higher
derivatives vanish; so `derivativeAction f` is additive and agrees with the linear extension
(`Polynomial.lhom_ext'`). The degree bound and the value at `0` come from
`Polynomial.iterate_derivative_X_pow_eq_smul`. Multiplicativity is checked on `xⁿ`:
`∑ᵢ ∑ⱼ fᵢ gⱼ Dⁱ⁺ʲ xⁿ` regroups to `∑ₖ (fg)ₖ Dᵏ xⁿ` by `PowerSeries.coeff_mul`. The Leibniz rule
is `Dᵏ(x q) = x Dᵏ q + k Dᵏ⁻¹ q`, by induction from `Polynomial.derivative_mul`.

**Checks.**
- `e^t` acts as `E¹`: `e^D (3x⁴ − x + 2) = 3(x + 1)⁴ − (x + 1) + 2` (script).
- `(2t + t²)(D) x³ = 6x² + 6x`.
- `(f(D) xᵏ)(0) = k! fₖ` for `f = log(1 + t)` and `k ≤ 6` (script).
- The Leibniz rule for `f = e^{2t}/(1 − t)` and `q = x³ − x` (script).
- Negative control: multiplication by `x` raises the degree, so it is no `f(D)`.

### 1.2 Shift-invariant operators

*Needs:* 1.1; Mathlib `Subalgebra.centralizer`, `Subalgebra.mem_centralizer_iff`,
`Polynomial.taylor`, `Polynomial.taylor_taylor`, `Polynomial.taylor_derivative`.

**Definition** (`shiftInvariant`): the subalgebra of `Module.End R R[X]` centralizing every
`Eᵃ` (Rota–Kahaner–Odlyzko, Section 2, p. 687).

- **Membership** (`mem_shiftInvariant`): `T` is shift-invariant iff `T Eᵃ = Eᵃ T` for every `a`.
- **Examples** (`taylor_mem_shiftInvariant`): every shift `Eᵃ` and every `f(D)` is
  shift-invariant.

Corollaries in prose:
- **Boole's formula** `Eᵃ = e^{aD}` (Kung–Rota–Yan, 4.3.1, p. 189) and `E − I = (e^t − 1)(D)`.
  Tau Ceti's `Polynomial.taylorExp_smul_derivative'` identifies `Eᵃ` with the exponential of the
  derivation `aD`, `Derivation.taylorExp_apply_eq_sum` expands it as `∑ₖ aᵏ Dᵏ/k!`, and 1.1
  identifies the sum with `(rescale a (exp A))(D)`.
- Shift-invariant operators commute with one another, by 1.3.

*Proof route.* Membership is `Subalgebra.mem_centralizer_iff`. Shifts commute by
`Polynomial.taylor_taylor`, and `Eᵃ` commutes with `D` by `Polynomial.taylor_derivative`, hence
with every `Dᵏ` and every `f(D)`.

**Checks.**
- `E − I` has indicator `e^t − 1`, so `E − I = (e^t − 1)(D)` on `xⁿ`, `n ≤ 6` (script).
- `Eᵃ`, `D` and `E − I` commute with every `Eᵇ`.
- Negative control: multiplication by `x` is not shift-invariant: `D(x · x²) = 3x²` while
  `x D(x²) = 2x²`, so it does not even commute with `D`.

### 1.3 The indicator and the isomorphism theorem

*Needs:* 1.1, 1.2; Mathlib `HasUniqueDiv.of_module_rat`; Tau Ceti
`Polynomial.eq_zero_of_eval_natCast_eq_zero`, `Polynomial.taylorExp_smul_derivative'`.

**Definition** (`indicator`): `indicator T = ∑ₖ (T xᵏ)(0) tᵏ/k!` (Rota–Kahaner–Odlyzko,
Section 4, p. 694).

- **Indicator of `f(D)`** (`indicator_derivativeActionₗ`): `indicator f(D) = f`
  (Rota–Kahaner–Odlyzko, Theorem 3, p. 692).
- **Representation** (`derivativeActionₗ_indicator`): a shift-invariant `T` is `f(D)` for its
  indicator `f` (Rota–Kahaner–Odlyzko, Theorem 2, p. 691; Roman, Theorem 2.2.7, p. 15).
- **Injectivity** (`derivativeActionₗ_injective`): `f(D)` determines `f`.
- **Characterizations** (`mem_shiftInvariant_iff`): `T` is shift-invariant iff it commutes with
  `D`, iff it is some `f(D)` (Roman, Corollaries 2.2.8–2.2.9, pp. 16–17).
- **Isomorphism theorem** (`exists_algEquiv_shiftInvariant`): an `A`-algebra isomorphism
  `A⟦t⟧ ≃ shiftInvariant A` given by `f ↦ f(D)` (Rota–Kahaner–Odlyzko, Theorem 3, p. 692;
  Kung–Rota–Yan, 4.3.5, p. 194).
- **Invertibility** (`isUnit_derivativeActionₗ_iff`): `f(D)` is invertible iff `f(0)` is a unit
  (Rota–Kahaner–Odlyzko, Theorem 3, Corollary 1, p. 692).

*Proof route.* The indicator of `f(D)` is 1.1's value at `0`. For the representation, shift
invariance gives `(T xⁿ)(a) = (Eᵃ T xⁿ)(0) = (T (x + a)ⁿ)(0) = ∑ₖ (n choose k) aⁿ⁻ᵏ (T xᵏ)(0)`,
which is `(f(D) xⁿ)(a)` by the same expansion of `f(D)`. The two polynomials agree at every natural
number, so they are equal by Tau Ceti's `Polynomial.eq_zero_of_eval_natCast_eq_zero` with
`HasUniqueDiv.of_module_rat`. Injectivity follows from the indicator. Commuting with `D` implies
commuting with `Eᵃ = ∑ₖ aᵏ Dᵏ/k!` (1.2). Conversely a shift-invariant `T` is some `f(D)`, which
commutes with `D = t(D)` by the multiplicativity of 1.1. The isomorphism is the algebra map
of 1.1 corestricted, bijective by the representation and injectivity. If `f(0)` is a unit, `f` is
invertible and so is `f(D)`. Conversely the inverse of a shift-invariant unit is shift-invariant,
hence some `g(D)` with `fg = 1`.

**Checks.**
- `indicator (E − I) = e^t − 1` and `indicator f(D) = f` for `f = log(1 + t)` (script).
- `(1/(1 − t))(D) x³ = x³ + 3x² + 6x + 6`, the inverse of `(1 − t)(D) = I − D` on `x³`.
- Negative control: multiplication by `x` has indicator `0` but is not `0(D)`; the
  representation needs shift invariance.
- Negative control: `D` itself is not invertible: it kills `1`, and `t` has `t(0) = 0`.

### Dependencies

Mathlib; Tau Ceti `Polynomial.taylorExp_smul_derivative'`,
`Polynomial.eq_zero_of_eval_natCast_eq_zero`; [SpecialFunctionsOrthogonalPolynomialsGeneral]
10.3 (`derivativeAction`).

## Layer 2: the polynomials of `g(t) e^{x φ(t)}`

### 2.1 Sheffer polynomials of a pair

*Needs:* Mathlib `PowerSeries.exp`, `PowerSeries.coeff_exp`, `PowerSeries.subst`,
`PowerSeries.coeff_subst'`, `PowerSeries.HasSubst.of_constantCoeff_zero'`, `PowerSeries.map`.

**Definition** (`shefferPoly`): `shefferPoly g φ n = n! [tⁿ] g(t) e^{x φ(t)}`, computed in
`PowerSeries A[X]`.

- **Generating function** (`mk_shefferPoly`): `∑ₙ sₙ tⁿ/n! = g(t) e^{x φ(t)}`.
- **Degree** (`natDegree_shefferPoly`): if `g(0)` and `φ′(0)` are units and `φ(0) = 0`, then
  `deg sₙ = n` with leading coefficient `g(0) φ′(0)ⁿ`.
- **Values at zero** (`eval_zero_shefferPoly`): if `φ(0) = 0`, then `sₙ(0) = n! [tⁿ] g`.

Corollary in prose: `shefferPoly 1 X n = xⁿ`, from `PowerSeries.coeff_exp` and 2.2.

*Proof route.* The generating function is the definition. Expand
`e^{x φ} = ∑ₖ xᵏ φᵏ/k!` (`PowerSeries.coeff_subst'`): the coefficient of `xᵏ` in `sₙ` is
`n!/k! [tⁿ] g φᵏ`, which vanishes for `k > n` when `φ(0) = 0` and equals `g(0) φ′(0)ⁿ` at
`k = n`. At `x = 0` only `k = 0` survives.

**Checks.**
- `g = 1/(1 − 2t)`, `φ = 3t + t²`: `deg sₙ = n` with leading coefficient `3ⁿ`, and
  `sₙ(0) = n! 2ⁿ`, for `n ≤ 6` (script).
- `shefferPoly 1 X n = xⁿ` for `n ≤ 7`.
- Negative control: `φ = t²`, with `φ′(0) = 0`, gives `s₁ = 0` and `s₂ = 2x`; the degree
  hypothesis on `φ′(0)` is needed.

### 2.2 Row polynomials of exponential Riordan arrays

*Needs:* 2.1; BellPolynomialsAndRiordanArrays 6.1 (`expRiordanArray`) and 6.2.

- **Coefficients** (`coeff_shefferPoly`): if `φ(0) = 0`, the coefficient of `xᵏ` in `sₙ` is the
  entry `[g, φ]_{n,k} = n!/k! [tⁿ] g φᵏ` (Shapiro et al., Theorem 6.12, p. 140).

*Proof route.* The coefficient computation of 2.1. It is the row-polynomial corollary of
BellPolynomialsAndRiordanArrays 6.2, read in `PowerSeries A[X]` rather than over `A[y]`.

**Checks.**
- For `g = 1/(1 − 2t)`, `φ = 3t + t²` all coefficients agree with `n!/k! [tⁿ] g φᵏ`, `n ≤ 6`
  (script).
- `(1, e^t − 1)` gives the Touchard polynomials, row `4` being `x⁴ + 6x³ + 7x² + x`.
- Negative control: the ordinary Riordan array `(g, φ)` differs by `k!/n!`; its entry `(2, 1)` for
  `(1, e^t − 1)` is `1/2`, not `S(2, 1) = 1`.

### 2.3 Operators on Sheffer polynomials

*Needs:* 1.1, 2.1; Mathlib `PowerSeries.derivative_subst`, `PowerSeries.derivative_exp`,
`PowerSeries.subst_mul`; [SpecialFunctionsOrthogonalPolynomialsGeneral] 10.3 (`IsSheffer`).

- **`D` multiplies by `φ`** (`derivativeActionₗ_shefferPoly`): if `φ(0) = 0`, then
  `σ(D) sₙ(g, φ) = sₙ(g σ(φ), φ)` for every series `σ`.
- **Index shift** (`shefferPoly_X_mul`): `sₙ₊₁(t g, φ) = (n + 1) sₙ(g, φ)`.
- **Bridge** (`isSheffer_iff_eq_shefferPoly`): if `g(0) = 1`, `φ(0) = 0` and `φ′(0) = 1`, then
  `IsSheffer p g φ` holds iff `p = shefferPoly g φ`.

*Proof route.* Coefficientwise, `D e^{x φ} = φ e^{x φ}` in `PowerSeries A[X]`; so `Dᵏ` multiplies
the generating function by `φᵏ`, and `σ(D)` by `σ(φ)` (`PowerSeries.coeff_subst'`; the sum is
finite in each degree). The index shift is `[tⁿ⁺¹] t F = [tⁿ] F`. The bridge compares
`IsSheffer`'s generating function with `mk_shefferPoly` and takes degrees from 2.1.

**Checks.**
- `σ = e^t − 1`, `g = 1/(1 − 2t)`, `φ = 3t + t²`: both sides agree for `n ≤ 6` (script).
- The index shift for the same pair, `n ≤ 6` (script).
- `g = 1`, `φ = t`, `σ = t`: `D xⁿ = n xⁿ⁻¹`, both sides of the first headline.
- Negative control: the bridge needs `φ′(0) = 1`: `shefferPoly 1 (2t)` has generating function
  `e^{2xt}`, which `IsSheffer` rejects.

### Dependencies

Layer 1; BellPolynomialsAndRiordanArrays 6.1 and 6.2;
[SpecialFunctionsOrthogonalPolynomialsGeneral] 10.3.

## Layer 3: delta operators and basic sequences

### 3.1 Delta operators

*Needs:* 1.3.

**Definition** (`IsDeltaOperator`): `Q` is shift-invariant and `Q x = c` for a unit `c`
(Rota–Kahaner–Odlyzko, p. 687).

- **Delta series** (`isDeltaOperator_derivativeActionₗ_iff`): `f(D)` is a delta operator iff
  `f(0) = 0` and `f′(0)` is a unit (Rota–Kahaner–Odlyzko, Theorem 3, Corollary 2, p. 693). The
  reverse direction for `f′(0) = 1` is stated in [SpecialFunctionsOrthogonalPolynomialsGeneral]
  10.3, for `v(D)` with `v` the inverse of a normalized `u`; the headline here is its extension
  to unit `f′(0)` together with the converse.
- **Kernel and degree** (`IsDeltaOperator.apply_eq_zero_iff`): `Q p = 0` iff `p` is constant,
  and `deg Q p = deg p − 1` (Rota–Kahaner–Odlyzko, Propositions 1–2, pp. 687–688).

Corollary in prose: the indicator of a delta operator has constant term `0` and a unit linear
coefficient, by the first headline and 1.3.

*Proof route.* `f(D) x = f₀ x + f₁`, so `f(D) x` is a constant exactly when `f₀ = 0`, and then the
constant is `f₁`. For the kernel and degree write `Q = f(D)` (1.3); on `p` of degree `n` with
leading coefficient `a`, `Q p` has leading term `n f₁ a xⁿ⁻¹`, nonzero since `n` and `f₁` are
units.

**Checks.**
- `E − I` and `I − E⁻¹` are delta operators with `Q x = 1`.
- `E − I` kills constants and sends `x⁵` to a polynomial of degree `4` (script).
- Negative control: `D²` is not a delta operator: `D² x = 0` is not a unit.
- Negative control: `D + I` is not: `(D + I) x = x + 1` is not constant.

### 3.2 Basic sequences

*Needs:* 2.1, 2.3, 3.1; Mathlib `PowerSeries.substInvOfIsUnit`,
`PowerSeries.subst_substInvOfIsUnit_right`.

**Definition** (`IsBasicSequence`): `p₀ = 1`, `deg pₙ = n`, `pₙ₊₁(0) = 0` and
`Q pₙ₊₁ = (n + 1) pₙ` (Rota–Kahaner–Odlyzko, p. 688, where the degree condition is part of
Proposition 3).

- **Existence and uniqueness** (`IsDeltaOperator.existsUnique_isBasicSequence`): every delta
  operator over a nontrivial `A` has exactly one basic sequence (Rota–Kahaner–Odlyzko,
  Proposition 3, p. 688; Kung–Rota–Yan, Lemma 4.3.2, p. 190).
- **Generating function** (`isBasicSequence_iff_eq_shefferPoly`): the basic sequence of `f(D)` is
  `shefferPoly 1 f̄`, with generating function `e^{x f̄(t)}` (Rota–Kahaner–Odlyzko, Theorem 3,
  Corollary 3, p. 693; Kung–Rota–Yan, Theorem 4.3.3, pp. 190–191; Roman, Theorem 2.4.3, p. 25).

*Proof route.* By 2.3, `f(D) sₙ₊₁(1, f̄) = sₙ₊₁(f(f̄), f̄) = sₙ₊₁(t, f̄) = (n + 1) sₙ(1, f̄)`, using
`PowerSeries.subst_substInvOfIsUnit_right`. Degrees and values at `0` come from 2.1, so
`shefferPoly 1 f̄` is basic. For uniqueness, the difference `dₙ` of two basic sequences satisfies
`Q dₙ₊₁ = (n + 1) dₙ`; by induction `dₙ = 0` forces `dₙ₊₁` to be constant (3.1), and
`dₙ₊₁(0) = 0` makes it `0`. Existence for a delta operator `Q` uses `Q = f(D)` from 1.3 and 3.1.

**Checks.**
- `f = 2t + t²`, `f̄ = √(1 + t) − 1`: `shefferPoly 1 f̄` is basic for `f(D)`, with `p₁ = x/2` and
  `p₂ = x²/4 − x/4` (script).
- `D` has basic sequence `xⁿ`.
- Negative control: `(x)ₙ` is not basic for `I − E⁻¹`: `(I − E⁻¹)(x² − x) = 2x − 2`, not `2x`.
- Negative control: `(x − 1)ₙ` satisfies `(E − I) sₙ₊₁ = (n + 1) sₙ` but `s₁(0) = −1`.

### 3.3 Binomial type

*Needs:* 3.2; Mathlib `PowerSeries.exp_mul_exp_eq_exp_add`, `HasUniqueDiv.of_module_rat`; Tau
Ceti `Polynomial.eq_zero_of_eval_natCast_eq_zero`.

**Definition** (`IsBinomialType`): `deg pₙ = n` and
`pₙ(x + y) = ∑ₖ (n choose k) pₖ(x) pₙ₋ₖ(y)` for all `x`, `y` (Rota–Kahaner–Odlyzko, p. 687).

- **Basic sequences are of binomial type** (`IsBasicSequence.isBinomialType`)
  (Rota–Kahaner–Odlyzko, Theorem 1, p. 689).
- **Characterization** (`isBinomialType_iff`): a sequence of binomial type with `p₀ = 1` and
  unit coefficient of `x` in `p₁` is the basic sequence of a delta operator, and conversely
  (Rota–Kahaner–Odlyzko, Theorem 1, pp. 689–691; Kung–Rota–Yan, Theorem 4.3.3, pp. 190–191;
  Roman, Theorem 2.4.7, p. 26).

Corollaries in prose:
- Over a field of characteristic `0` the two extra conditions follow from binomial type: `n = 0`
  gives `p₀ = p₀²`, and `p₀ ≠ 0` since otherwise `p₁ = 0`; the coefficient of `x` in `p₁` is
  nonzero because `deg p₁ = 1`. This is the classical statement.
- A sequence is of binomial type with these two conditions iff its generating function is
  `e^{x u(t)}` for a series `u` with `u(0) = 0` and `u′(0)` a unit, by the characterization and
  3.2.

*Proof route.* By 3.2 the generating function is `e^{x f̄}`, and
`e^{(x + y) f̄} = e^{x f̄} e^{y f̄}` (`PowerSeries.exp_mul_exp_eq_exp_add` after substitution);
evaluating at `x`, `y` and comparing coefficients of `tⁿ/n!` gives the identity; `p₁ = c x`
with `c (Q x) = 1`, so `c` is a unit. Conversely, the pointwise identity is an identity in
`A[x, y]`: for each natural `y` both sides agree at every natural `x`, and then as polynomials in
`y` over `A[x]` they agree at every natural `y` (Tau Ceti
`Polynomial.eq_zero_of_eval_natCast_eq_zero` twice, with `HasUniqueDiv.of_module_rat`). At
`x = y = 0` induction gives `pₙ(0) = 0` for `n ≥ 1`. The coefficient of `y` gives
`p′ₙ = ∑ₖ (n choose k) pₖ p′ₙ₋ₖ(0)`, so `F = ∑ₙ pₙ tⁿ/n!` satisfies `∂ₓF = u F` with
`u = ∑ₙ p′ₙ(0) tⁿ/n!`. Hence `F e^{−x u}` has coefficients with zero derivative, constant over a
`ℚ`-algebra, and equal to their value `1` at `x = 0`. So `F = e^{x u}`, with `u(0) = 0` and
`u′(0) = c` a unit, and 3.2 makes `p` the basic sequence of `ū(D)`.

**Checks.**
- `xⁿ`, `(x)ₙ`, `x⁽ⁿ⁾`, the Touchard polynomials and the basic sequence of `2t + t²` are of
  binomial type, `n ≤ 6` (script).
- Negative control: `xⁿ + 1` is not: at `n = 0`, `2 ≠ 4`.
- Negative control: the Hermite polynomials `Heₙ`, with `He₂ = x² − 1`, are not.
- Negative control: `(x + 1)ⁿ` is not: `p₁(0) = 1`.
- Negative control for the extra hypotheses: over `ℚ[s]`, `pₙ = (s x)ⁿ` is of binomial type with
  `deg pₙ = n`, but `p₁ = s x` and a delta operator would need `Q x = 1/s`; over `ℚ × ℚ`,
  `pₙ = (1, 0) xⁿ` is of binomial type with `p₀ ≠ 1`.

### 3.4 Named delta operators

*Needs:* 1.2, 3.2; Mathlib `descPochhammer`, `descPochhammer_map`, `ascPochhammer`,
`ascPochhammer_map`, `ascPochhammer_succ_comp_X_add_one`, `Polynomial.Monic.natDegree_map`,
`PowerSeries.log`, `PowerSeries.subst_log_exp_sub_one`,
`PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X`, `PowerSeries.exp_pow_eq_rescale_exp`,
`fwdDiff_iter_eq_sum_shift`, `Nat.stirlingSecond`; Tau Ceti
`TauCeti.fwdDiff_descPochhammer_succ_eval`, `TauCeti.monic_descPochhammer`,
`TauCeti.fwdDiff_iter_pow_apply_zero`.

- **Forward difference** (`isBasicSequence_descPochhammer`): `E − I` is a delta operator with basic
  sequence the falling factorials `(x)ₙ` (Rota–Kahaner–Odlyzko, p. 742; Roman, Example 2,
  pp. 28–29).
- **Backward difference** (`isBasicSequence_ascPochhammer`): `I − E⁻¹` is a delta operator with
  basic sequence the rising factorials `x⁽ⁿ⁾` (Rota–Kahaner–Odlyzko, p. 742; Roman, p. 63).
- **Touchard polynomials** (`touchard`, `isBasicSequence_touchard`): `Tₙ = ∑ₖ S(n, k) xᵏ` is the
  basic sequence of `log(I + D)` (Rota–Kahaner–Odlyzko, p. 747; Roman, §4.1.3, pp. 63–64;
  Kung–Rota–Yan, p. 214).

Corollaries in prose: `D` has basic sequence `xⁿ`, from `Polynomial.derivative_X_pow`; the
binomial identities of `(x)ₙ`, `x⁽ⁿ⁾` and `Tₙ`, by 3.3.

*Proof route.* Forward difference: Tau Ceti's `TauCeti.fwdDiff_descPochhammer_succ_eval`, applied
in the ring `A[X]` at the point `x`, is `(x + 1)ₙ₊₁ − (x)ₙ₊₁ = (n + 1)(x)ₙ` after
`descPochhammer_map`. Degrees come from `TauCeti.monic_descPochhammer`. Backward difference:
`ascPochhammer_succ_comp_X_add_one` composed with `x − 1`; degrees from monicity over `ℕ`,
`ascPochhammer_map` and `Polynomial.Monic.natDegree_map`. Touchard: `log(1 + t)` has inverse
`e^t − 1` (`PowerSeries.subst_log_exp_sub_one`, `PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X`),
so by 3.2 the basic sequence is `shefferPoly 1 (e^t − 1)`. By 2.2 its coefficients are
`n!/k! [tⁿ](e^t − 1)ᵏ`. Expanding `(e^t − 1)ᵏ = ∑ⱼ (k choose j)(−1)ᵏ⁻ʲ e^{jt}`
(`PowerSeries.exp_pow_eq_rescale_exp`) gives `n! [tⁿ](e^t − 1)ᵏ = ∑ⱼ (k choose j)(−1)ᵏ⁻ʲ jⁿ`,
the `k`-th forward difference of `tⁿ` at `0` (`fwdDiff_iter_eq_sum_shift`), which is
`k! S(n, k)` by `TauCeti.fwdDiff_iter_pow_apply_zero`.

**Checks.**
- `(x)ₙ` is basic for `E − I` and `x⁽ⁿ⁾` for `I − E⁻¹`, `n ≤ 6` (script).
- `T₄ = x⁴ + 6x³ + 7x² + x`, and `Tₙ(1) = 1, 1, 2, 5, 15, 52, 203` are the Bell numbers.
- `Tₙ` is basic for `log(I + D)`, `n ≤ 6` (script).
- Negative control: `Tₙ` is not basic for `D`: `D T₂ = 2x + 1`, not `2 T₁ = 2x`.

### Dependencies

Layers 1–2; Tau Ceti `TauCeti.fwdDiff_descPochhammer_succ_eval`, `TauCeti.monic_descPochhammer`,
`TauCeti.fwdDiff_iter_pow_apply_zero`.

## Layer 4: Sheffer and Appell sequences

### 4.1 Sheffer sequences

*Needs:* 1.3, 2.3, 3.2; Mathlib `PowerSeries.isUnit_iff_constantCoeff`,
`PowerSeries.subst_substInvOfIsUnit_left`; [SpecialFunctionsOrthogonalPolynomialsGeneral] 10.3.

**Definition** (`IsShefferSequence`): `s = shefferPoly g φ` with `g(0)` a unit, `φ(0) = 0` and
`f(φ) = t` for the indicator `f` of `Q`. This is the generating-function form
(Rota–Kahaner–Odlyzko, Proposition 5, p. 702; Kung–Rota–Yan, Theorem 4.4.1, p. 205) of the
definition by lowering (Rota–Kahaner–Odlyzko, p. 698).

- **Sheffer sequences of `f(D)`** (`isShefferSequence_derivativeActionₗ_iff`): for `f(0) = 0` and
  `f′(0)` a unit, they are the `shefferPoly g f̄` with `g(0)` a unit (Roman, Theorem 2.3.4,
  p. 18, in Roman's convention).
- **`S⁻¹ pₙ`** (`isShefferSequence_iff_exists_unit`): for a delta operator `Q` with basic sequence
  `p`, `s` is Sheffer for `Q` iff `S sₙ = pₙ` for an invertible shift-invariant `S`
  (Rota–Kahaner–Odlyzko, Proposition 1, pp. 698–699, and Proposition 5, p. 702).
- **Sheffer identity** (`IsShefferSequence.eval_add`):
  `sₙ(x + y) = ∑ₖ (n choose k) sₖ(x) pₙ₋ₖ(y)` (Rota–Kahaner–Odlyzko, Proposition 2, pp. 700–701;
  Roman, Theorem 2.3.9, p. 21).

Corollaries in prose:
- With `S = σ(D)`, the generating function is `σ(f̄)⁻¹ e^{x f̄}`, from
  `derivativeActionₗ_shefferPoly`.
- **Lowering criterion.** For `f(0) = 0`, `f′(0)` a unit and `s₀` a unit constant, `s` is Sheffer
  for `f(D)` iff `deg sₙ = n` and `f(D) sₙ₊₁ = (n + 1) sₙ` (Rota–Kahaner–Odlyzko, definition,
  p. 698, with Proposition 5, p. 702; Roman, Theorem 2.3.7, p. 20). This is the lowering
  criterion of [SpecialFunctionsOrthogonalPolynomialsGeneral] 10.3, which is stated for
  `f′(0) = 1` and `s₀ = 1`, transported by `t ↦ t/f′(0)` and division by `s₀`, with the bridge
  of 2.3.

*Proof route.* By 1.3 and `PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X`, `f(φ) = t` forces
`φ = f̄`. Given `s = shefferPoly g f̄`, take `σ = g⁻¹(f)`, a unit by
`PowerSeries.isUnit_iff_constantCoeff`; then `σ(f̄) = g⁻¹` and 2.3 gives
`σ(D) sₙ = sₙ(1, f̄) = pₙ`. Conversely `S = σ(D)` with `σ(0)` a unit (1.3), and
`sₙ = σ⁻¹(D) pₙ = sₙ(σ⁻¹(f̄), f̄)`. The Sheffer identity:
`g e^{(x + y) f̄} = (g e^{x f̄}) e^{y f̄}`,
evaluated at `x`, `y`, with coefficients compared as in 3.3.

**Checks.**
- `s = shefferPoly (1/(1 + t)) log(1 + t) = (x − 1)ₙ` is Sheffer for `E − I`, and `E sₙ = (x)ₙ`
  (script).
- The Sheffer identity for this `s` with `p = (x)ₙ`, `n ≤ 6` (script).
- `(E − I) sₙ₊₁ = (n + 1) sₙ`, the lowering criterion, for the same `s`.
- Negative control: `s` is not basic, since `s₁(0) = −1`.

### 4.2 Appell sequences

*Needs:* 4.1; Mathlib `Polynomial.coeff_iterate_derivative`, `Polynomial.bernoulli`,
`Polynomial.derivative_bernoulli`, `Polynomial.hermite`.

**Definition** (`IsAppell`): `deg sₙ = n` and `s′ₙ₊₁ = (n + 1) sₙ` (Roman, Section 2.5,
pp. 26–27).

- **Binomial form** (`isAppell_iff`): `s` is Appell iff `s₀ ≠ 0` and
  `sₙ(x) = ∑ₖ (n choose k) sₖ(0) xⁿ⁻ᵏ` for every `n` (Kung–Rota–Yan, p. 209; Roman,
  Theorems 2.5.3–2.5.6, p. 27).

Corollaries in prose:
- Appell sequences with `s₀` a unit are the Sheffer sequences for `D`, with generating function
  `A(t) e^{xt}` (Roman, Theorem 2.5.3, p. 27); this is 4.1 with `f = t`, and in normalized form
  [SpecialFunctionsOrthogonalPolynomialsGeneral] 10.3 with `u = t`.
- The Bernoulli polynomials (Mathlib `Polynomial.derivative_bernoulli`), the Hermite polynomials
  `Heₙ` ([SpecialFunctionsOrthogonalPolynomialsGeneral] 10.3) and the Euler polynomials
  (EulerAndNorlundPolynomials 1.2 and 1.5) are Appell (Roman, Examples 4 and 5, p. 30).

*Proof route.* By induction `Dʲ sₙ = n!/(n − j)! sₙ₋ⱼ`, and the coefficient of `xʲ` is
`(Dʲ sₙ)(0)/j!` (`Polynomial.coeff_iterate_derivative`); this is the binomial form. If `s₀ = 0`,
then `s′₁ = 0`, so `s₁` is constant, contradicting `deg s₁ = 1`. Conversely the binomial form has
leading coefficient `s₀(0) ≠ 0` and the derivative relation term by term.

**Checks.**
- Bernoulli: `B′ₙ₊₁ = (n + 1) Bₙ` and the binomial form, with
  `Bₙ(0) = 1, −1/2, 1/6, 0, −1/30` (script).
- `Heₙ` satisfies the binomial form, `n ≤ 6` (script).
- Negative control: `(x)ₙ` is not Appell: `D (x)₂ = 2x − 1 ≠ 2x`.
- Negative control: with `s₀ = 0` the binomial form has no `xⁿ` term, so `deg sₙ < n`.

### Dependencies

Layers 1–3; [SpecialFunctionsOrthogonalPolynomialsGeneral] 10.3; EulerAndNorlundPolynomials 1.2
and 1.5 (prose only).

## Layer 5: expansion, Pincherle derivative, transfer and Abel polynomials

### 5.1 The expansion theorem

*Needs:* 1.3, 2.3, 3.2; Mathlib `PowerSeries.subst_comp_subst_apply`,
`PowerSeries.subst_substInvOfIsUnit_left`.

- **First expansion theorem** (`IsBasicSequence.expansion`): for a delta operator `Q` with basic
  sequence `p` and a shift-invariant `T`,
  `T r = ∑_{k ≤ deg r} (T pₖ)(0)/k! Qᵏ r` (Rota–Kahaner–Odlyzko, Theorem 2, p. 691;
  Kung–Rota–Yan, 4.3.4, p. 193).
- **Series form** (`IsBasicSequence.indicator_eq_subst`): the indicator of `T` is
  `(∑ₖ (T pₖ)(0) tᵏ/k!)(f)`, with `f` the indicator of `Q` (Roman, Theorem 2.4.1, p. 25).

Corollary in prose: the isomorphism theorem relative to `Q`, `g ↦ g(Q)` from `A⟦t⟧` onto
`shiftInvariant A` (Rota–Kahaner–Odlyzko, Theorem 3, p. 692), by the series form and 1.3.

*Proof route.* Write `T = τ(D)` and `Q = f(D)` (1.3, 3.1), so `p = shefferPoly 1 f̄` (3.2). By 2.3
and 2.1, `(T pₖ)(0) = (sₖ(τ(f̄), f̄))(0) = k! [tᵏ] τ(f̄)`, so the series is `τ(f̄)`, and
`τ(f̄)(f) = τ` by `PowerSeries.subst_comp_subst_apply` and
`PowerSeries.subst_substInvOfIsUnit_left`. Apply 1.1: `Qᵏ = (fᵏ)(D)` kills `r` for `k > deg r`.

**Checks.**
- Newton's formula: `r(x + a) = ∑ₖ (a)ₖ/k! (E − I)ᵏ r` for `r = x⁴ − 2x` and `a = 5/2`, where
  every `(a)ₖ` is nonzero (script).
- `D = ∑ₖ (−1)ᵏ⁻¹ (k − 1)!/k! (E − I)ᵏ`, Gregory's `log(I + Δ)`, on `x⁴ − 2x` (script).
- `T = Eᵃ`, `Q = D`: the expansion is Taylor's formula `r(x + a) = ∑ₖ aᵏ/k! Dᵏ r`.

### 5.2 The Pincherle derivative

*Needs:* 1.1, 1.3; Mathlib `LinearMap.mulLeft`, `PowerSeries.derivative`.

**Definition** (`pincherleDeriv`): `T′ = T x − x T` (Rota–Kahaner–Odlyzko, Section 4, p. 694).

- **Pincherle derivative of `f(D)`** (`pincherleDeriv_derivativeActionₗ`): `f(D)′ = f′(D)`
  (Rota–Kahaner–Odlyzko, Proposition 2, p. 695).
- **Invertibility** (`IsDeltaOperator.isUnit_pincherleDeriv`): the Pincherle derivative of a delta
  operator is invertible (Rota–Kahaner–Odlyzko, p. 696).

Corollaries in prose: `(TS)′ = T′S + TS′` (Rota–Kahaner–Odlyzko, Proposition 3, p. 695), by
expanding the definition; the Pincherle derivative of a shift-invariant operator is
shift-invariant (Rota–Kahaner–Odlyzko, Proposition 1, p. 694), by the first headline and 1.3.

*Proof route.* The first headline is the Leibniz rule of 1.1. For a delta operator `Q = f(D)`,
`Q′ = f′(D)` with `f′(0) = f₁` a unit (3.1), invertible by 1.3.

**Checks.**
- `(E − I)′ = E`, on `xᵏ`, `k ≤ 6` (script).
- `D′ = I`.
- Negative control: `(D²)′ = 2D` is not invertible; `D²` is not a delta operator.

### 5.3 The transfer formulas

*Needs:* 3.2, 5.2; Mathlib `PowerSeries.eq_X_mul_shift_add_const`; FormalLagrangeInversion 4.1
and 4.3.

- **Factorization** (`isDeltaOperator_iff_exists_derivative_mul`): `Q` is a delta operator iff
  `Q = D P` with `P` invertible and shift-invariant (Rota–Kahaner–Odlyzko, Proposition 4, p. 695;
  Kung–Rota–Yan, Lemma 4.3.8, p. 195).
- **Transfer formulas** (`IsBasicSequence.transfer`): for the basic sequence `p` of `D P`,
  `pₙ₊₁ = x P⁻⁽ⁿ⁺¹⁾ xⁿ` and `pₙ = (D P)′ P⁻⁽ⁿ⁺¹⁾ xⁿ` (Rota–Kahaner–Odlyzko, Theorem 4, formulas (1)
  and (3), p. 695; Roman, Theorem 3.8.1, p. 50; Kung–Rota–Yan, Proposition 4.3.10, p. 196).
- **Recurrence** (`IsBasicSequence.succ_eq_X_mul`): `pₙ₊₁ = x (Q′)⁻¹ pₙ` (Rota–Kahaner–Odlyzko,
  Theorem 4, formula (4), pp. 695–696; Roman, Corollary 3.7.2, p. 50).

*Proof route.* Factorization: `f = t π` with `π₀ = f₁` (`PowerSeries.eq_X_mul_shift_add_const`),
so `f(D) = D π(D)` with `π(D)` invertible by 1.3; conversely `D P x = D(P x)` is the unit constant
`P`'s indicator at `0`. First transfer formula: with `P = π(D)`, `f = t π`, and
`f̄ = t (1/π)(f̄)` is FormalLagrangeInversion 4.1's solution with `φ = 1/π`. Its power corollary of
4.3, `n [tⁿ] f̄ᵏ = k [tⁿ⁻ᵏ] π⁻ⁿ`, makes the coefficient of `xᵏ` in `pₙ`, `n!/k! [tⁿ] f̄ᵏ` (2.2),
equal to `(n − 1)!/(k − 1)! [tⁿ⁻ᵏ] π⁻ⁿ`. That is the coefficient of `xᵏ` in `x P⁻ⁿ xⁿ⁻¹` by 1.1.
Second formula: with `w = P⁻⁽ⁿ⁺¹⁾ xⁿ`, the definition of `Q′` gives
`Q(x w) = x Q w + Q′ w`, and `Q w = n P⁻ⁿ xⁿ⁻¹`, so `(n + 1) pₙ = n pₙ + Q′ w`. The recurrence
inverts `Q′` (5.2) in the second formula and substitutes into the first.

**Checks.**
- `f = 2t + t²`, `P = 2 + D`: `pₙ₊₁ = x (2 + D)⁻⁽ⁿ⁺¹⁾ xⁿ` agrees with 3.2, `n ≤ 6` (script).
- For the Abel polynomials, `P = Eᶻ`, all three formulas hold for `n ≤ 6`, with
  `(Q′)⁻¹ = (e^{−zt}/(1 + zt))(D)` (script).
- `P = I`: `pₙ₊₁ = x · xⁿ`, the basic sequence of `D`.

### 5.4 The Abel polynomials

*Needs:* 3.2, 3.3, 4.1, 5.3; Mathlib `Polynomial.taylor_X_pow`, `MvPolynomial.map_injective`;
[SpecialFunctionsOrthogonalPolynomialsGeneral] 10.3.

**Definition** (`abelPolynomial`): `A₀ = 1` and `Aₙ(x; z) = x (x − nz)ⁿ⁻¹` for `n ≥ 1`, over a
commutative ring.

- **Basic sequence** (`isBasicSequence_abelPolynomial`): `D Eᶻ` is a delta operator with basic
  sequence `Aₙ(x; z)` (Rota–Kahaner–Odlyzko, p. 744; Roman, Example 3, p. 29, and §4.1.5, p. 72;
  Kung–Rota–Yan, p. 197).
- **Sheffer sequence** (`isShefferSequence_X_sub_C_pow`): `(x − nz)ⁿ` is a Sheffer sequence for
  `D Eᶻ` (Roman, §4.1.5, p. 73).
- **Binomial identity** (`eval_add_abelPolynomial`): over every commutative ring,
  `Aₙ(x + y) = ∑ₖ (n choose k) Aₖ(x) Aₙ₋ₖ(y)` (Comtet, [1f], p. 129; Kung–Rota–Yan, p. 197).
- **Abel's identity** (`add_pow_eq_sum_abelPolynomial`): over every commutative ring,
  `(x + y)ⁿ = ∑ₖ (n choose k) Aₖ(x; z) (y + kz)ⁿ⁻ᵏ` (Comtet, Theorem B, [1b], p. 128;
  Rota–Kahaner–Odlyzko, p. 745; Roman, (4.1.9), p. 73).

Corollaries in prose:
- For `z` a unit, the generating function `e^{x f̄}`, `f = t e^{zt}`, is `e^{−(x/z) T(−zt)}` for the
  tree function `T` of FormalLagrangeInversion 7.2; its coefficient formula
  `[tⁿ] e^{aT} = a (a + n)ⁿ⁻¹/n!` recovers `Aₙ`.
- Comtet's expansion of a polynomial `r(a) = ∑ₖ Aₖ(a; u) r⁽ᵏ⁾(ku)/k!` (Comtet, [1e], p. 129) is
  the expansion theorem 5.1 for `Q = D Eᵘ` at `T = Eᵃ`.

*Proof route.* `Eᶻ` is invertible with inverse `E⁻ᶻ` (`Polynomial.taylor_taylor`), so 5.3
applies with `P = Eᶻ`: `pₙ₊₁ = x E⁻⁽ⁿ⁺¹⁾ᶻ xⁿ = x (x − (n + 1)z)ⁿ` by `Polynomial.taylor_X_pow`. For
the Sheffer sequence, `D Eᶻ (x − nz)ⁿ = n (x − (n − 1)z)ⁿ⁻¹`, `s₀ = 1` and `D Eᶻ = f(D)` with
`f = t e^{zt}`, `f′(0) = 1` (Boole's formula, 1.2); the lowering criterion of
[SpecialFunctionsOrthogonalPolynomialsGeneral] 10.3 with the bridge of 2.3 and 4.1 concludes. The
two identities hold over the `ℚ`-algebra `ℚ[x, y, z]`, by 3.3 and by the Sheffer identity of 4.1
with `y + nz` in place of `y`. Both sides have integer coefficients, so they hold in `ℤ[x, y, z]`
(`MvPolynomial.map_injective`) and then in every commutative ring by evaluation.

**Checks.**
- `A₃(x; z) = x³ − 6z x² + 9z² x`, and `Aₙ` is basic for `D Eᶻ`, `n ≤ 6` (script).
- `D Eᶻ (x − nz)ⁿ = n (x − (n − 1)z)ⁿ⁻¹` for `n ≤ 6` (script).
- Abel's identity symbolically for `n ≤ 6`, and at `x = 1`, `y = 2`, `z = 3`, `n = 4`, both sides
  `81` (script).
- `z = 0`: `Aₙ = xⁿ` and Abel's identity is the binomial theorem.
- Negative control: `Aₙ(x; 1)` is not basic for `D`: `D A₂ = 2x − 2`, not `2x`.

### Dependencies

Layers 1–4; FormalLagrangeInversion 4.1 and 4.3, 7.2 (prose only);
[SpecialFunctionsOrthogonalPolynomialsGeneral] 10.3.

## Layer 6: umbral composition, the Sheffer group and connection constants

### 6.1 Umbral composition

*Needs:* Mathlib `Polynomial.lsum`, `Polynomial.lhom_ext'`, `LinearMap.toSpanSingleton`.

**Definitions** (`umbralLinearMap`, `umbralComp`): the linear map `xᵏ ↦ sₖ`, and the umbral
composition `rₙ(𝐬) = ∑ₖ aₙₖ sₖ` of `rₙ = ∑ₖ aₙₖ xᵏ` with `s` (Roman, Section 3.4, (3.4.4),
p. 41).

- **Monoid laws** (`umbralComp_assoc`): umbral composition is associative with two-sided identity
  `(xⁿ)`, and the linear map of the composite of `s` with `u` is
  `umbralLinearMap u ∘ₗ umbralLinearMap s`.

*Proof route.* Both sides of each identity are linear maps that agree on every `xᵏ`
(`Polynomial.lhom_ext'`).

**Checks.**
- The Touchard polynomials composed with `(x)ₙ` give `xⁿ`, `n ≤ 6` (script).
- `(xⁿ)` composed with `s` is `s` (script).
- Negative control: umbral composition is not commutative: `((x)ₙ)` composed with `((x + 1)ⁿ)`
  has second term `x² + x`, and `((x + 1)ⁿ)` composed with `((x)ₙ)` has `x² + x + 1` (script).

### 6.2 Umbral composition of Sheffer polynomials

*Needs:* 2.2, 6.1; BellPolynomialsAndRiordanArrays 6.2.

- **Composition law** (`umbralComp_shefferPoly`): if `f(0) = l(0) = 0`, the umbral composition of
  `shefferPoly g f` with `shefferPoly h l` is `shefferPoly (g · h(f)) (l(f))` (Roman, Theorem 3.5.5,
  p. 44, in Roman's convention; Rota–Kahaner–Odlyzko, Theorem 7, p. 708).

*Proof route.* By 2.2, `sₙ(g, f) = ∑ₖ [g, f]ₙₖ xᵏ`. Composing gives
`∑ⱼ ∑ₖ [g, f]ₙₖ [h, l]ₖⱼ xʲ`, which is `∑ⱼ [g · h(f), l(f)]ₙⱼ xʲ` by the product of exponential
Riordan arrays, BellPolynomialsAndRiordanArrays 6.2.

**Checks.**
- `(1/(1 − t), t + t²)` composed with `(e^t, 2t)`: both sides agree for `n ≤ 6` (script).
- `g = 1`, `f = t`: the left factor is `(xⁿ)` and the law reduces to the identity of 6.1.
- Negative control: the order matters: `shefferPoly (h · g(l)) (f(l))` differs (script).

### 6.3 The Sheffer group

*Needs:* 4.1, 6.2; BellPolynomialsAndRiordanArrays 2.1 and 6.3.

**Definition** (`RiordanGroup.toSheffer`): the Sheffer sequence `shefferPoly d h` of `(d, h)`,
the row polynomials of `RiordanGroup.toExpMatrix`.

- **Products** (`RiordanGroup.toSheffer_mul`): `toSheffer (x * y)` is the umbral composition of
  `toSheffer x` with `toSheffer y` (Shapiro et al., Theorem 6.13, p. 141; Roman, Theorem 3.5.5,
  p. 44, in Roman's convention).
- **Identity** (`RiordanGroup.toSheffer_one`): `toSheffer 1 = (xⁿ)`.
- **Injectivity** (`RiordanGroup.toSheffer_injective`): an element is determined by its Sheffer
  sequence.
- **Image** (`RiordanGroup.range_toSheffer`): the image of `toSheffer` is the set of Sheffer
  sequences of delta operators (Shapiro et al., Theorem 6.12, p. 140).

Corollaries in prose: the Sheffer sequences form a group under umbral composition, transported
along `RiordanGroup.toSheffer`; the coefficient of `xᵏ` in `toSheffer x n` is
`RiordanGroup.toExpMatrix x n k`, by 2.2.

*Proof route.* The product law of BellPolynomialsAndRiordanArrays 2.1,
`(d, h)(e, g) = (d · e(h), g(h))`, with 6.2. Injectivity: 2.2 with the faithfulness of the
exponential representation, BellPolynomialsAndRiordanArrays 6.3. Image: 4.1 and 3.1. The series
`φ` of a Sheffer sequence satisfies `f(φ) = t` with `f′(0)` a unit, so `φ′(0)` is a unit.

**Checks.**
- `(t/(e^t − 1), t)` maps to the Bernoulli polynomials (script).
- The identity `(1, t)` maps to `(xⁿ)`.
- Negative control: outside the group, `(0, t)` and `(0, 2t)` give the same zero sequence.

### 6.4 Binomial-type and Appell subgroups

*Needs:* 3.3, 4.2, 6.3; BellPolynomialsAndRiordanArrays 2.3.

- **Binomial type** (`RiordanGroup.isBinomialType_toSheffer_iff`): `toSheffer x` is of binomial
  type iff `x` lies in the Lagrange subgroup (Shapiro et al., Theorem 6.14, p. 142; Roman,
  Theorem 3.4.6, p. 41).
- **Appell** (`RiordanGroup.isAppell_toSheffer_iff`): `toSheffer x` is Appell iff `x` lies in the
  Appell subgroup (Shapiro et al., Theorem 6.14, p. 142; Rota–Kahaner–Odlyzko, Theorem 7,
  Corollary 2, p. 709).

Corollaries in prose: the Appell sequences under umbral composition are isomorphic to the units of
`A⟦t⟧`, and the binomial-type sequences to the formal coordinates, by the isomorphisms of
BellPolynomialsAndRiordanArrays 2.3. In particular umbral composition of Appell sequences is
commutative.

*Proof route.* Binomial type: by 3.3 and the gf, `d e^{(x + y) h} = d² e^{(x + y) h}` as series
in `t` with polynomial coefficients, so `d = d²`, and `d` is a unit, so `d = 1`; the converse is
3.2 and 3.3. Pointwise identities over `A` are polynomial identities because a polynomial over a
`ℚ`-algebra that vanishes at `0, 1, 2, …` is `0` (Tau Ceti
`Polynomial.eq_zero_of_eval_natCast_eq_zero`). Appell: `D` multiplies by `h` and the index shift
multiplies by `t` (2.3), so Appell means `sₙ(d h, h) = sₙ(t d, h)`; the values at `0` (2.1) give
`d h = t d`, and `d` is a unit, so `h = t`.

**Checks.**
- `(1, e^t − 1)` gives the Touchard polynomials, of binomial type (script).
- Negative control: `(e^t, e^t − 1)` does not give a sequence of binomial type (script).
- Negative control: `(1, t + t²)` does not give an Appell sequence (script).
- The Appell sequences of `(e^{2t}, t)` and `(1/(1 − t), t)` commute under umbral composition
  (script).

### 6.5 Connection constants

*Needs:* 3.2, 3.4, 6.2; Mathlib `PowerSeries.subst_comp_subst_apply`; StirlingLahAndBellNumbers
1.1, 4.2, 6.1 and 6.4.

- **Connection constants** (`IsBasicSequence.eq_sum_connection`): if `p` and `q` are the basic
  sequences of `f(D)` and `h(D)`, then `pₙ = ∑ₖ cₙₖ qₖ` with `cₙₖ` the entries of `[1, h(f̄)]`,
  so `∑ₙ cₙₖ tⁿ/n! = h(f̄(t))ᵏ/k!` (Roman, Chapter 5, §1, pp. 131–132; Rota–Kahaner–Odlyzko,
  Theorem 7, Corollary 4, p. 710; Kung–Rota–Yan, Corollary 4.5.3, pp. 213–214).

Corollaries in prose, each the headline with a column generating function:
- `xⁿ = ∑ₖ S(n, k) (x)ₖ`, with `[1, e^t − 1]`, whose entries are `S(n, k)` by 3.4; Tau Ceti's
  `TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval` is the same identity at points.
- `(x)ₙ = ∑ₖ s(n, k) xᵏ`, with `[1, log(1 + t)]` (StirlingLahAndBellNumbers 1.1 and 4.2). The
  expansion itself is a prose corollary of StirlingLahAndBellNumbers 1.2, which owns the
  coefficients of the falling factorial.
- `x⁽ⁿ⁾ = ∑ₖ L(n, k) (x)ₖ`, with `[1, t/(1 − t)]` (StirlingLahAndBellNumbers 6.1 and 6.4; Roman,
  Chapter 5, Example 1, p. 133). The expansion is [SpecialFunctionsGamma] 4.3 over `ℂ`, and a
  prose corollary of StirlingLahAndBellNumbers 6.3 over every commutative ring.

*Proof route.* `h̄(h(f̄)) = f̄` by `PowerSeries.subst_comp_subst_apply` and
`PowerSeries.subst_substInvOfIsUnit_left`. So 6.2 with `(1, h(f̄))` followed by `(1, h̄)` gives
`shefferPoly 1 f̄`, which is `p` by 3.2; the coefficients of the left factor are the entries by
2.2.

**Checks.**
- The three named expansions for `n ≤ 6`, with `S(5, 3) = 25`, `s(5, 2) = −50` and `L(4, 2) = 36`
  (script).
- `x⁽⁴⁾ = ∑ₖ L(4, k) (x)ₖ` reconstructs the rising factorial (script).
- `f = h`: `[1, t]` is the identity and `pₙ = qₙ`.
- Negative control: `[1, f(h̄)]`, the composite in the wrong order, expresses `q` in terms of `p`;
  for `S` it gives `s(n, k)` instead.

### Dependencies

Layers 2–4; BellPolynomialsAndRiordanArrays 2.1, 2.3, 6.2 and 6.3; StirlingLahAndBellNumbers 1.1,
4.2, 6.1 and 6.4.

## Scope and ownership

The roadmap is complete when every target is a theorem with the hypotheses stated here, every
owned definition has the API its Checks name, and every statement in `Suggested.lean` is proved.

Owned here:
- `derivativeActionₗ`, `shiftInvariant`, `indicator`, the representation and isomorphism theorems
  (Layer 1);
- `shefferPoly` with its generating function, coefficients and operator rules (Layer 2);
- `IsDeltaOperator`, `IsBasicSequence`, `IsBinomialType`, `touchard` and the named delta operators
  (Layer 3);
- `IsShefferSequence`, `IsAppell` with the Sheffer identity and the binomial form (Layer 4);
- the expansion theorem, `pincherleDeriv`, the transfer formulas and `abelPolynomial` with Abel's
  identity (Layer 5);
- `umbralLinearMap`, `umbralComp`, `RiordanGroup.toSheffer` with the subgroup correspondence and
  the connection constants (Layer 6).

**Not owned here.**
- The action `derivativeAction` of a series on polynomials, the normalized Sheffer systems
  `IsSheffer` with their lowering criterion, the Sheffer property of the Bernoulli polynomials,
  and the Hermite polynomials `Heₙ` are [SpecialFunctionsOrthogonalPolynomialsGeneral] 10.3. This
  roadmap consumes them: the lowering criterion for general `f′(0)` and `s₀` (4.1) and the
  Appell generating function (4.2) are prose corollaries of that section, and 2.3 bridges its
  `IsSheffer` to `shefferPoly`. That section also observes that `v(D)` commutes with
  translations and is a delta operator when `v(0) = 0` and `v′(0) = 1`; here 1.2 and 3.1 own the
  general statements, with `v′(0)` a unit, their converses, and the subalgebra
  `shiftInvariant`. Existence and uniqueness of basic sequences is there the case `f = 1` of its
  lowering criterion under `u′(0) = 1`; 3.2 owns it for every delta operator. The backward
  difference of functions and the rising factorials as functions are its 10.1; 3.4 works with
  operators on `A[x]`.
- The Euler polynomials and their Sheffer property are EulerAndNorlundPolynomials 1.2 and 1.5.
- The exponential Riordan arrays, their product, the Riordan group with its exponential
  representation, and the Appell and Lagrange subgroups are BellPolynomialsAndRiordanArrays 2.1,
  2.3, 6.1–6.3. Its row-polynomial corollary of 6.2 is the coefficient formula of 2.2 here, and
  its Downstream section names the Sheffer correspondence and umbral composition, which are
  Layer 6 here.
- Lagrange inversion and the tree function are FormalLagrangeInversion 4.1, 4.3 and 7.2; they
  enter the transfer formulas (5.3) and a prose corollary of 5.4.
- The signed Stirling numbers of the first kind, the Lah numbers and their column generating
  functions are StirlingLahAndBellNumbers 1.1, 4.2, 6.1 and 6.4. The column generating function
  of `S(n, k)` is ExponentialFormulaAndLabelledStructures 2.2; 3.4 obtains the coefficients it
  needs from Tau Ceti's forward differences instead. The connection constants of 6.5 are prose
  instances: the expansion of `(x)ₙ` in powers is StirlingLahAndBellNumbers 1.2, and that of
  `x⁽ⁿ⁾` in falling factorials is [SpecialFunctionsGamma] 4.3 over `ℂ`, with its prose
  corollary over every commutative ring in StirlingLahAndBellNumbers 6.3. The inverse relations
  of StirlingLahAndBellNumbers 1.4 and 6.3 are the group inverse of 6.3 here read on these
  arrays.
- Mathlib owns `Polynomial.taylor`, the Pochhammer polynomials, `PowerSeries.subst`,
  `PowerSeries.substInvOfIsUnit`, `PowerSeries.exp` and `PowerSeries.log`. Tau Ceti owns Boole's
  formula `Polynomial.taylorExp_smul_derivative'`, the forward difference of the falling
  factorials `TauCeti.fwdDiff_descPochhammer_succ_eval`, and `TauCeti.FormalCoordinate`.
- The Gregory–Newton expansion of a polynomial in binomial polynomials is
  [ClassicalArithmeticCompletion] 3.38; 5.1 gives Newton's formula only as a Check.

## Exact supplier contracts

### From Mathlib

- `Polynomial.taylor`, `Polynomial.taylor_taylor`, `Polynomial.taylor_derivative`,
  `Polynomial.taylor_X_pow`: shifts (1.2, 5.4).
- `Polynomial.derivative`, `Polynomial.derivative_mul`, `Polynomial.derivative_X_pow`,
  `Polynomial.iterate_derivative_X_pow_eq_smul`, `Polynomial.coeff_iterate_derivative`: the
  derivative (1.1, 3.4, 4.2).
- `Polynomial.lsum`, `Polynomial.lhom_ext'`, `LinearMap.toSpanSingleton`, `LinearMap.mulLeft`,
  `Subalgebra.centralizer`, `Subalgebra.mem_centralizer_iff`: linear maps on `A[x]` (1.1, 1.2,
  5.2, 6.1).
- `HasUniqueDiv.of_module_rat`: polynomial identities from values at natural numbers (1.3,
  3.3).
- `descPochhammer`, `descPochhammer_map`, `ascPochhammer`, `ascPochhammer_map`,
  `ascPochhammer_succ_comp_X_add_one`, `Polynomial.Monic.natDegree_map`, `Nat.stirlingSecond`,
  `fwdDiff_iter_eq_sum_shift`: factorial polynomials, Stirling numbers and finite differences
  (3.4).
- `PowerSeries.subst`, `PowerSeries.HasSubst.of_constantCoeff_zero'`, `PowerSeries.coeff_subst'`,
  `PowerSeries.subst_mul`, `PowerSeries.subst_comp_subst_apply`, `PowerSeries.map`: substitution
  (Layers 2, 5, 6).
- `PowerSeries.substInvOfIsUnit`, `PowerSeries.subst_substInvOfIsUnit_right`,
  `PowerSeries.subst_substInvOfIsUnit_left`, `PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X`:
  the compositional inverse (3.2, 3.4, 4.1, 5.1, 6.5).
- `PowerSeries.exp`, `PowerSeries.coeff_exp`, `PowerSeries.exp_mul_exp_eq_exp_add`,
  `PowerSeries.exp_pow_eq_rescale_exp`, `PowerSeries.derivative_exp`, `PowerSeries.log`,
  `PowerSeries.subst_log_exp_sub_one`: the exponential and the logarithm (2.1, 3.3, 3.4).
- `PowerSeries.derivative`, `PowerSeries.derivative_subst`, `PowerSeries.coeff_mul`,
  `PowerSeries.eq_X_mul_shift_add_const`, `PowerSeries.isUnit_iff_constantCoeff`: series
  calculus (1.1, 2.3, 4.1, 5.2, 5.3).
- `Polynomial.bernoulli`, `Polynomial.derivative_bernoulli`, `Polynomial.hermite`: examples
  (4.2).
- `MvPolynomial.map_injective`: the universal-coefficient route (5.4).

### From Tau Ceti

- `Polynomial.taylorExp_smul_derivative'`, `Derivation.taylorExp_apply_eq_sum`
  (`TauCeti/RingTheory/Derivation/TaylorExp.lean`): over a commutative `ℚ`-algebra, the shift
  `Eᵃ` is the exponential of the derivation `aD`, a finite sum on each polynomial (1.2, 1.3).
- `Polynomial.eq_zero_of_eval_natCast_eq_zero` (`TauCeti/Algebra/Group/ForwardDiff.lean`): a
  polynomial over a commutative ring with unique division by naturals that vanishes at
  `0, …, deg p` is `0` (1.3, 3.3, 6.4).
- `TauCeti.fwdDiff_descPochhammer_succ_eval`, `TauCeti.monic_descPochhammer`,
  `TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval`
  (`TauCeti/RingTheory/Polynomial/Pochhammer.lean`): the forward difference of the falling
  factorial, its monicity over every ring, and `xⁿ = ∑ₖ S(n, k)(x)ₖ` at points (3.4, 6.5).
- `TauCeti.fwdDiff_iter_pow_apply_zero` (`TauCeti/Algebra/Group/ForwardDiff.lean`): the `k`-th
  forward difference of `tⁿ` at `0` is `k! S(n, k)`, over every ring (3.4).
- `TauCeti.FormalCoordinate` (`TauCeti/RingTheory/PowerSeries/Coordinate/Basic.lean`): the
  composition group underlying `RiordanGroup` (Layer 6).

### From SpecialFunctionsOrthogonalPolynomialsGeneral

- 10.3: `derivativeAction v p = ∑_{k ≤ deg p} vₖ Dᵏ p` over a commutative ring, and
  `IsSheffer p f u` over a `ℚ`-algebra, with `f(0) = 1`, `u(0) = 0`, `u′(0) = 1`, `deg pₙ = n`
  and `∑ pₙ tⁿ/n! = f(t) e^{x u(t)}` (verbatim copies). Its lowering criterion: for such `u`, the
  system is Sheffer for some `f` iff `p₀ = 1`, `deg pₙ = n` and `ū(D) pₙ₊₁ = (n + 1) pₙ`, over a
  nontrivial `ℚ`-algebra (4.1, 4.2, 5.4). The Hermite polynomials `Heₙ` are Sheffer with
  `f = e^{−t²/2}`, `u = t` (4.2).

### From BellPolynomialsAndRiordanArrays

- 2.1: `riordanAction`, `RiordanGroup` with `RiordanGroup.d`, `RiordanGroup.h` (verbatim copies)
  and the product law `(d, h)(e, g) = (d · e(h), g(h))` with identity `(1, t)` (6.3).
- 2.3: `RiordanGroup.appellSubgroup` and `RiordanGroup.lagrangeSubgroup` (verbatim copies), whose
  members are the `(d, t)` and the `(1, h)`, with the isomorphisms of the Appell subgroup with the
  units and of the Lagrange subgroup with the formal coordinates (6.4).
- 6.1: `expRiordanArray` (verbatim copy).
- 6.2: if `f(0) = 0`, `∑ⱼ [g, f]ₙⱼ [e, l]ⱼₖ = [g · e(f), l(f)]ₙₖ` (2.2, 6.2).
- 6.3: `RiordanGroup.toExpMatrix` (verbatim copy), multiplicative and injective (6.3).

### From FormalLagrangeInversion

- 4.1: over a commutative ring, the solution `w = t φ(w)` exists, is unique, and equals the
  compositional inverse of `t/φ` when `φ(0)` is a unit (5.3).
- 4.3: Lagrange inversion `n [tⁿ] H(w) = [tⁿ⁻¹] H′ φⁿ`, with the power corollary
  `n [tⁿ] wᵏ = k [tⁿ⁻ᵏ] φⁿ` (5.3).
- 7.2: the tree function `T = t e^T` with `[tⁿ] e^{aT} = a (a + n)ⁿ⁻¹/n!` (5.4, prose only).

### From StirlingLahAndBellNumbers

- 1.1: the signed Stirling numbers of the first kind `s(n, k)` (6.5).
- 4.2: `k! ∑ₙ s(n, k) tⁿ/n! = log(1 + t)ᵏ` (6.5).
- 6.1 and 6.4: the Lah numbers `L(n, k)` and `k! ∑ₙ L(n, k) tⁿ/n! = (t/(1 − t))ᵏ` (6.5).

### From EulerAndNorlundPolynomials

- 1.2 and 1.5: the Euler polynomials are Appell and Sheffer with `f = 2/(e^t + 1)` (4.2, prose
  only).

## Beyond this roadmap

- **The classical umbral calculus** of Blissard and Bell, with linear functionals on `A[x]` and
  the umbral algebra of Roman, Chapter 2, §1, of which the operators here are the adjoints.
- **Umbral operators and umbral shifts** as operators (Roman, Sections 3.4 and 3.6), the adjoint
  characterization, and the recurrence of Sheffer sequences through the Sheffer shift
  (Roman, Theorem 3.7.1, p. 49).
- **The converse of the Sheffer identity** (Rota–Kahaner–Odlyzko, Proposition 6, p. 703: the
  identity characterizes Sheffer sequences), the **second expansion theorem**
  (Rota–Kahaner–Odlyzko, Theorem 6, p. 699), and recurrence characterizations of Sheffer
  sequences by an arbitrary delta operator (Rota–Kahaner–Odlyzko, Section 6, p. 703).
- **Duplication formulas** and connection constants between two Sheffer sequences that are not
  basic (Roman, Chapter 5, §1, pp. 132–133), beyond the basic case of 6.5.
- **Comtet's expansion for formal series** `f(t) = ∑ₖ t (t − ku)ᵏ⁻¹ f⁽ᵏ⁾(ku)/k!` (Comtet,
  Theorem C, [1g], p. 130), of which 5.4 gives the polynomial case.
- **`q`-analogues** of the operator calculus and the finite operator calculus in several
  variables.

## Prior formalization

- [lean-COMB](https://github.com/bjbraams/lean-COMB) (Apache-2.0), by the author of this roadmap, at commit
  8341dcc, proves without `sorry` most of this roadmap in other forms, written to its own
  statements and cited here as a source, not as the specification. Its statements are over a
  field of characteristic `0` unless noted, where this roadmap has a commutative `ℚ`-algebra.
  - COMB/UmbralCalculus/ShiftInvariant.lean: the action as evalDeriv over a commutative semiring,
    with evalDerivAlgHom, natDegree_evalDeriv_le, evalDeriv_taylor, shiftInvariant as the same
    centralizer, indicator with indicator_evalDeriv, evalDeriv_indicator,
    mem_shiftInvariant_iff_exists, evalDeriv_injective, the isomorphism shiftInvariantEquiv,
    and Boole's formula taylor_eq_evalDeriv_exp with taylor_one_sub_one_eq_evalDeriv. The
    characterization by commuting with `D` and the invertibility criterion are not there.
  - COMB/UmbralCalculus/BasicSequence.lean: IsDeltaOperator with a nonzero constant,
    isDeltaOperator_evalDeriv_iff, IsDeltaOperator.eq_C_of_apply_eq_zero, IsBasicSequence as a
    structure, IsDeltaOperator.existsUnique_isBasicSequence, IsBasicSequence.eq_shefferPoly, and
    the pairs isBasicSequence_X_pow, isBasicSequence_descPochhammer,
    isBasicSequence_ascPochhammer and isBasicSequence_touchard.
  - COMB/UmbralCalculus/RowPolynomial.lean: rowPolynomial, umbralComp, umbralLinearMap with
    umbralComp_assoc, shefferPoly defined as the row polynomial of expRiordanArray (where 2.1
    defines it by its generating function), egf_shefferPoly, evalDeriv_shefferPoly,
    shefferPoly_X_mul_succ and umbralComp_shefferPoly.
  - COMB/UmbralCalculus/BinomialType.lean: IsBinomialType, IsBasicSequence.isBinomialType,
    isBinomialType_iff and isBinomialType_iff_egf.
  - COMB/UmbralCalculus/Expansion.lean: pincherle over a commutative ring with
    pincherle_evalDeriv, IsDeltaOperator.expansion, isDeltaOperator_derivative_mul,
    isUnit_pincherle_derivative_mul, and the transfer formulas IsBasicSequence.eq_X_mul_inv_pow,
    IsBasicSequence.eq_pincherle_mul_inv_pow and IsBasicSequence.succ_eq_X_mul_pincherle_inv. The
    decomposition of a delta operator as `D P` is not there.
  - COMB/UmbralCalculus/Sheffer.lean: IsShefferSequence by a generating function,
    isShefferSequence_iff_exists_evalDeriv, isShefferSequence_of_apply_succ (the lowering
    criterion), IsShefferSequence.eval_add, IsAppell with isAppell_iff_isShefferSequence,
    isAppell_iff_egf and isAppell_iff_eval, and the Bernoulli, Euler and Hermite examples.
  - COMB/UmbralCalculus/Composition.lean: a ShefferGroup structure with shefferEquiv from the
    Riordan group, RiordanGroup.toSheffer with toSheffer_mul, toSheffer_one,
    toSheffer_injective and exists_toSheffer_eq, and the subgroups binomialTypeSubgroup and
    appellSubgroup with appellEquiv.
  - COMB/UmbralCalculus/Connection.lean: IsBasicSequence.eq_sum_connection with
    X_pow_eq_sum_stirlingSecond_smul_descPochhammer and
    descPochhammer_eq_sum_stirlingFirst_smul_X_pow.
  - COMB/UmbralCalculus/Abel.lean: abelPolynomial over a commutative ring, with
    isBasicSequence_abelPolynomial, isBinomialType_abelPolynomial, eval_add_abelPolynomial,
    isShefferSequence_X_sub_C_pow and add_pow_eq_sum_abelPolynomial over a field of
    characteristic `0`, where 5.4 has every commutative ring.
  - COMB/RiordanArray/Sheffer.lean: egf_rowPolynomial_expRiordanArray and
    isShefferSequence_rowPolynomial_expRiordanArray, the correspondence of 2.2 and 6.3 from the
    side of the arrays.
- Three Mathlib pull requests, each depending on the one before and all closed without merge,
  are related work:
  - #39410, "Hopf algebra structure on polynomials (𝔾ₐ)": the coproduct `Δ(x) = x ⊗ 1 + 1 ⊗ x`
    on `R[X]`, the setting in which binomial type is a coalgebra condition.
  - #39465, "delta operators and Rota's classification": `IsBinomialType`, shift equivariance,
    `IsDeltaOperator`, `IsBasicSequence`, monomials and falling factorials of binomial type, and
    basic sequences of binomial type (Layer 3 here, 3.3 and 3.4).
  - #39498, "umbral operators via generating functions": over a `ℚ`-algebra, the delta series of
    `Q`, the basic sequence by the coefficients of its inverse, the umbral operator `xⁿ ↦ pₙ` and
    the lowering property (Layers 3 and 6 here, 3.2 and 6.1).
  [SpecialFunctionsOrthogonalPolynomialsGeneral] cites #39498 by title.

## References

- G.-C. Rota, D. Kahaner and A. Odlyzko, *On the foundations of combinatorial theory. VIII.
  Finite operator calculus*, J. Math. Anal. Appl. 42 (1973), 684–760. Used: Section 2, p. 687;
  Propositions 1–2, pp. 687–688; p. 688 and Proposition 3, p. 688; Theorem 1, pp. 689–691;
  Theorem 2, p. 691; Theorem 3 and Corollary 1, p. 692; Corollaries 2–3, p. 693; Section 4 and
  Proposition 1, p. 694; Propositions 2–4 and Theorem 4, p. 695; p. 696; p. 698; Proposition 1,
  pp. 698–699; Theorem 6, p. 699; Proposition 2, pp. 700–701; Proposition 5, p. 702;
  Proposition 6 and Section 6, p. 703; Theorem 7, p. 708; Theorem 7, Corollary 2, p. 709;
  Corollary 4, p. 710; p. 742; p. 744; p. 745; p. 747.
- S. Roman, *The Umbral Calculus*, Pure and Applied Mathematics 111, Academic Press, 1984. Used:
  (2.2.2), p. 12; (2.2.3), p. 13; Theorem 2.2.7, p. 15; Corollaries 2.2.8–2.2.9, pp. 16–17;
  Theorem 2.3.4, p. 18; Theorem 2.3.7, p. 20; Theorem 2.3.9, p. 21; Theorems 2.4.1 and 2.4.3,
  p. 25; Theorem 2.4.7, p. 26; Section 2.5, pp. 26–27; Example 2, pp. 28–29; Example 3, p. 29;
  Examples 4–5, p. 30; Section 3.4, (3.4.4), and Theorem 3.4.6, p. 41; Theorem 3.5.5, p. 44;
  Theorem 3.7.1, p. 49; Theorem 3.8.1 and Corollary 3.7.2, p. 50; pp. 63–64; §4.1.5,
  pp. 72–73; Chapter 5, §1, pp. 131–133.
- J. P. S. Kung, G.-C. Rota and C. H. Yan, *Combinatorics: The Rota Way*, Cambridge University
  Press, 2009. Used: 4.3.1, p. 189; Lemma 4.3.2 and Theorem 4.3.3, pp. 190–191; 4.3.4, p. 193;
  4.3.5, p. 194; Lemma 4.3.8, p. 195; Proposition 4.3.10, p. 196; p. 197; Theorem 4.4.1,
  p. 205; p. 209; Corollary 4.5.3, pp. 213–214; p. 214.
- L. Shapiro, R. Sprugnoli, P. Barry, G.-S. Cheon, T.-X. He, D. Merlini and W. Wang, *The Riordan
  Group and Applications*, Springer Monographs in Mathematics, 2022. Used: Theorem 6.12, p. 140;
  Theorem 6.13, p. 141; Theorem 6.14, p. 142.
- L. Comtet, *Advanced Combinatorics*, Reidel, 1974. Used: Theorem B, [1b], p. 128; [1e] and
  [1f], p. 129; Theorem C, [1g], p. 130.

[ClassicalArithmeticCompletion]: ../ClassicalArithmeticCompletion/README.md
[SpecialFunctionsGamma]: ../SpecialFunctionsGamma/README.md
[SpecialFunctionsOrthogonalPolynomialsGeneral]:
  ../SpecialFunctionsOrthogonalPolynomialsGeneral/README.md
