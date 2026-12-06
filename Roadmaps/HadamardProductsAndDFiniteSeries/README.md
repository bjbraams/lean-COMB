# Roadmap: Hadamard products, diagonals and D-finite series

**Summary.** Three classes of formal power series in one variable over a field `K` are nested:
rational series `P/Q`, algebraic series `f` with `P(x, f) = 0` for a nonzero polynomial `P`, and
D-finite series, which satisfy a linear differential equation `∑ pᵢ(x) f⁽ⁱ⁾ = 0` with polynomial
coefficients `pᵢ`, the last one nonzero. This roadmap builds the two coefficientwise operations
that move between the classes, the Hadamard product `∑ aₙ bₙ xⁿ` of `∑ aₙ xⁿ` and `∑ bₙ xⁿ` and
the diagonal `∑ a(n, n) xⁿ` of a series in two variables, and proves the classical closure
theorems:
- the Hadamard product of two rational series is rational, over every field;
- over a field of characteristic `0`, the Hadamard product of a rational and an algebraic series
  is algebraic;
- over every field, the diagonal of a rational series in two variables is algebraic;
- P-recursive sequences, those satisfying `∑ qⱼ(n) a(n + j) = 0` for all `n ≥ 0` with
  polynomial `qⱼ`, the last one nonzero, are closed under termwise products; since a series is
  D-finite exactly when its coefficient sequence is P-recursive (a theorem of Tau Ceti), D-finite
  series are closed under Hadamard products;
- every algebraic series is D-finite; in characteristic `0` a series annihilated by a nonzero
  polynomial of degree `d` in `y` satisfies a differential equation of order at most `d`;
- if `f` is D-finite and `g` is algebraic with `g(0) = 0`, then `f(g)` is D-finite.

The D-finite statements hold over every field because in characteristic `p > 0` the `p`-th
derivative of every series vanishes, so that every series is D-finite there; the substance is in
characteristic `0`. The roadmap also gives each object its basic API: the Hadamard product as a
bilinear map with its identity `1/(1 − x)`, its action of rescaling and of the Euler operator
`x d/dx`; the diagonal in any finite number of variables; rational series in several variables;
the closure of algebraic series under rescaling, inversion, substitution and, in characteristic
`0`, differentiation; P-recursive sequences with shifts, tails and partial sums; and D-finite
series under integration, as a subalgebra, with bounds on the orders of sums and products.

The roadmap rests on Tau Ceti's D-finite series (`PowerSeries.IsDFinite`), with its closure under
sums, products and differentiation and its equivalence with polynomial recurrences, and on
[ClassicalArithmeticCompletion](../ClassicalArithmeticCompletion/README.md) §2.26, whose
rationality predicate and characterization by linearly generated coefficient sequences it uses for
one-variable rational series. Mathlib supplies algebraic elements over a domain, which give the
subring of algebraic series, and the Weierstrass preparation and division theorems over a complete
local ring, which drive the diagonal theorem in every characteristic.
[DiophantineApproximationAndTranscendence](../DiophantineApproximationAndTranscendence/README.md)
§5.1 uses the same D-finite series for Siegel's E- and G-functions and owns minimal equations and
singular points.

Layer 1 defines the Hadamard product and the diagonal. Layer 2 treats rational series: arbitrary
denominators, the shift characterization, Hadamard products, and rational series in several
variables. Layer 3 proves the closure properties of algebraic series. Layer 4 proves the two
algebraicity theorems: rational ⊙ algebraic, and diagonals of bivariate rational series. Layer 5
defines P-recursive sequences and adds to the D-finite API: characteristic `p`, integration, the
subalgebra and order bounds. Layer 6 proves the closure of D-finite series under Hadamard products
and algebraic substitution and that algebraic series are D-finite.

[Suggested.lean](Suggested.lean) states, against the pinned Mathlib and Tau Ceti and each with
`sorry`, the headlines below that carry a Lean name, each with every conclusion this README
attaches to it, together with the definitions their statements need. It is not an exhaustive
acceptance test: the other headlines of this README are targets of the same standing, stated in
prose with their locators or proof routes.

Suggested home: `TauCeti/RingTheory/PowerSeries/Hadamard.lean` (Layer 1),
`TauCeti/RingTheory/PowerSeries/Rational.lean` (Layer 2),
`TauCeti/RingTheory/PowerSeries/Algebraic.lean` (Layers 3–4), and files beside
`TauCeti/RingTheory/PowerSeries/DFinite/Basic.lean` for Layers 5–6.

## Conventions

- **Series.** Mathlib's `PowerSeries R` (`R⟦X⟧`) and `MvPowerSeries σ R`, with
  `PowerSeries.rescale`, `PowerSeries.subst`, `PowerSeries.map` and the derivative `d⁄dX`. A
  series in two variables is a `MvPowerSeries (Fin 2) K` in `x = X 0` and `y = X 1`; the series
  `f(x)` and `g(y)` are `f.toMvPowerSeries 0` and `g.toMvPowerSeries 1`
  (`PowerSeries.toMvPowerSeries`).
- **Polynomial coefficients.** A polynomial `p ∈ k[X]` acts on `K⟦X⟧` through Mathlib's algebra
  instance `PowerSeries.algebraPolynomial`, so `p • f` is the product of `f` with the image of
  `p`. This is the action in Tau Ceti's `PowerSeries.IsDFinite` and in Mathlib's `IsAlgebraic`.
- **Rational series.** In one variable, `Sequences.IsRational f` is the predicate of
  [ClassicalArithmeticCompletion](../ClassicalArithmeticCompletion/README.md) §2.26:
  `f * Q = P` for polynomials with `Q.coeff 0 ≠ 0`. `Suggested.lean` carries a verbatim copy.
  In several variables, `MvPowerSeries.IsRational F` asks for `Q * F = P` with polynomials
  `P, Q` and `Q ≠ 0` (2.3), which in one variable is equivalent to the predicate of §2.26 (2.1).
- **Algebraic series** are the `f : K⟦X⟧` with `IsAlgebraic K[X] f`; they form Mathlib's
  subalgebra `Subalgebra.algebraicClosure K[X] K⟦X⟧`.
- **D-finite series** are Tau Ceti's `PowerSeries.IsDFinite k f` for a field `k` and a
  commutative `k`-algebra `K`: `∑ i ≤ n, pᵢ • f⁽ⁱ⁾ = 0` with `pᵢ ∈ k[X]` and `pₙ ≠ 0`. Its least
  order is Tau Ceti's `PowerSeries.dfiniteOrder`, which has the junk value `0` on series that
  are not D-finite. P-recursive sequences evaluate the polynomial coefficients at `(n : k)`.
- **Characteristic.** Every statement holds over every field unless `[CharZero K]` is written.
  Over a field of characteristic `p > 0` every series is D-finite and every sequence is
  P-recursive (5.1, 5.2); the D-finite theorems of Layer 6 are therefore stated without a
  characteristic hypothesis and are proved by cases on the characteristic.
- **Junk values.** Mathlib's `PowerSeries.inv` and `MvPowerSeries.inv` are `0` on series with
  zero constant coefficient (`PowerSeries.inv_eq_zero`, `MvPowerSeries.inv_eq_zero`); the
  inversion statements hold with this value. `PowerSeries.subst g f` is a junk value unless
  `PowerSeries.HasSubst g`; every substitution statement carries `constantCoeff g = 0`.
- **Namespace.** Implementations live in the `TauCeti` namespace; `Suggested.lean` states the
  prototypes in the namespace `COMB`, with Mathlib-style namespaces inside it.

## Layer 1: Hadamard products and diagonals

### 1.1 The Hadamard product

For a commutative semiring `R`, the Hadamard product of `f = ∑ aₙ Xⁿ` and `g = ∑ bₙ Xⁿ` is
`hadamard f g = ∑ aₙ bₙ Xⁿ` [EC1, §4.2, p. 471; EC2, §6.1, p. 182; FS, Appendix B.4, p. 748].

- **Definition** (`PowerSeries.hadamard`, `PowerSeries.coeff_hadamard`): `mk fun n ↦ aₙ * bₙ`.
- **Bilinearity** (`PowerSeries.hadamardBilin`, `PowerSeries.hadamardBilin_apply`): the
  Hadamard product as an `R`-bilinear map `R⟦X⟧ →ₗ[R] R⟦X⟧ →ₗ[R] R⟦X⟧`.
- **Commutative monoid** (`PowerSeries.hadamard_comm`, `PowerSeries.hadamard_assoc`,
  `PowerSeries.mk_one_hadamard`): commutative and associative, with identity the geometric
  series `mk 1 = ∑ Xⁿ`.
- **The constant one** (`PowerSeries.one_hadamard`): `hadamard 1 f = C (constantCoeff f)`.
- **Monomials** (`PowerSeries.monomial_hadamard`):
  `hadamard (monomial n a) f = monomial n (a * coeff n f)`.
- **Rescaling** (`PowerSeries.mk_pow_hadamard`): `hadamard (mk (c ^ ·)) f = rescale c f`.
- **Euler operator** (`PowerSeries.mk_natCast_hadamard`):
  `hadamard (mk fun n ↦ (n : R)) f = X * d⁄dX f`.
- **Coefficient maps** (`PowerSeries.map_hadamard`): for a ring homomorphism `φ : R →+* S`,
  `map φ (hadamard f g) = hadamard (map φ f) (map φ g)`.

*Proof route.* Every item is a comparison of coefficients through `PowerSeries.coeff_mk`,
`PowerSeries.coeff_rescale`, `PowerSeries.coeff_monomial`, `PowerSeries.coeff_derivative` and
`PowerSeries.coeff_map`.

**Checks.**
- `hadamard (1 + X) (1 + X) = 1 + X`, while `(1 + X) * (1 + X) = 1 + 2X + X²`: the Hadamard
  product is not the Cauchy product.
- Negative control for the identity: `hadamard 1 (exp ℚ) = 1`, not `exp ℚ`; the identity is
  `mk 1 = (1 − X)⁻¹`, and `hadamard (mk 1) (exp ℚ) = exp ℚ`.
- `hadamard (1 − 2X)⁻¹ (1 − 3X)⁻¹ = (1 − 6X)⁻¹` over `ℚ`.
- `hadamard (1 − X)⁻² (1 − X)⁻² = (1 + X)/(1 − X)³`: the coefficients are `(n + 1)²`.
- `hadamard (mk fun n ↦ (n : ℚ)) f = X f′` for `f = eˣ/(1 − X)`, checked through `X¹³`.
- `hadamard (7 X³) (exp ℚ) = (7/6) X³`.
- Bilinearity of `hadamardBilin`: `hadamardBilin ((1 − 2X)⁻¹ + 5 (1 − 3X)⁻¹) (exp ℚ)` equals
  `exp(2X) + 5 exp(3X)`, checked through `X¹³`.

*Needs:* Mathlib `PowerSeries.mk`, `PowerSeries.rescale`, `PowerSeries.map`,
`PowerSeries.coeff_derivative`.

### 1.2 Diagonals

For a finite type `σ` of variables, the diagonal of `F = ∑ a(ν) X^ν` is the one-variable series
`∑ₙ a(n, …, n) Xⁿ` [EC2, Definition 6.3.1, p. 194].

- **Definition** (`MvPowerSeries.diagonal`, `MvPowerSeries.coeff_diagonal`): the coefficient of
  `Xⁿ` is the coefficient of `∑ i, Finsupp.single i n`.
- **Linearity** (`MvPowerSeries.diagonalLinearMap`, `MvPowerSeries.diagonalLinearMap_apply`):
  the diagonal as an `R`-linear map.
- **Unit** (`MvPowerSeries.diagonal_one`): for nonempty `σ`, `diagonal 1 = 1`.
- **One variable** (`MvPowerSeries.diagonal_powerSeries`): for `σ = Unit`, the diagonal of
  `f : R⟦X⟧` is `f`.
- **Separated variables** (`MvPowerSeries.diagonal_toMvPowerSeries_mul`): in two variables, the
  diagonal of `f(x) g(y)` is `hadamard f g`.
- **Product variable** (`MvPowerSeries.diagonal_subst_X_mul_X`): over a commutative ring, the
  diagonal of `f(x y)` is `f`.

*Proof route.* Coefficient comparisons: `MvPowerSeries.coeff_one`, the coefficients of
`PowerSeries.toMvPowerSeries` (a `MvPowerSeries.rename`), `MvPowerSeries.coeff_mul` restricted to
the antidiagonal of `single 0 n + single 1 n`, and for `f(x y)` the coefficient formula of
`PowerSeries.subst`, where `(x y)ᵐ` contributes only to the monomial `single 0 m + single 1 m`.

**Checks.**
- The diagonal of `(1 − x − y)⁻¹ = ∑ C(i + j, i) xⁱ yʲ` is `∑ C(2n, n) xⁿ`
  [EC2, Example 6.3.2, pp. 194–195].
- The diagonal of `e^y/(1 − 2x)` is `hadamard (1 − 2X)⁻¹ (exp ℚ) = exp(2X)`, and the diagonal of
  `(1 − 3xy)⁻¹` is `(1 − 3X)⁻¹`.
- Linearity of `diagonalLinearMap`: the diagonal of `2 (1 − x − y)⁻¹ + 3 (1 − x y)⁻¹` is
  `2 ∑ C(2n, n) Xⁿ + 3 (1 − X)⁻¹`, checked through `X¹³`.
- Negative control: the diagonal is not multiplicative. `diagonal x = 0` and `diagonal y = 0`,
  but `diagonal (x y) = X`.
- For `σ` empty, the diagonal of the constant `c` is `c · mk 1 = c (1 − X)⁻¹`, since the empty
  tuple is "diagonal" at every `n`; this is why `diagonal_one` assumes `Nonempty σ`.

*Needs:* 1.1; Mathlib `PowerSeries.toMvPowerSeries`, `PowerSeries.subst`,
`MvPowerSeries.coeff_mul`.

### Dependencies

Mathlib only.

## Layer 2: rational series

### 2.1 Rational series and their shifts

`K` is a field and `Sequences.IsRational` is the predicate of ClassicalArithmeticCompletion
§2.26, which also proves that rational series form a subring of `K⟦X⟧` closed under Mathlib's
inverse, that they are the expansions of rational functions, and that `∑ aₙ Xⁿ` is rational
exactly when `(aₙ)` is linearly generated.

- **Arbitrary denominators** (`Sequences.isRational_iff_exists_ne_zero`): `f` is rational iff
  `f * Q = P` for polynomials with `Q ≠ 0` [EC2, p. 176].
- **Shifts** (`Sequences.isRational_iff_finiteDimensional_shifts`): `f` is rational iff the
  shifted series `∑ₙ aₙ₊ₘ Xⁿ`, `m ≥ 0`, span a finite-dimensional `K`-subspace of `K⟦X⟧`.
- **Coefficient fields** (`Sequences.IsRational.map`): for a field homomorphism `φ : K →+* L`,
  `map φ f` is rational when `f` is.
- **Rescaling** (`Sequences.IsRational.rescale`): `rescale a f` is rational for every `a : K`,
  including `a = 0`.

*Proof route.* Arbitrary denominators: write `Q = Xᵐ Q₀` with `Q₀.coeff 0 ≠ 0`; comparing the
coefficients below `Xᵐ` in `f * Xᵐ Q₀ = P` shows `Xᵐ ∣ P`, and cancelling `Xᵐ` (a non-zero-divisor)
gives `f * Q₀ = P / Xᵐ`. Shifts: by ClassicalArithmeticCompletion §2.26 rationality is linear
generation of `(aₙ)`; a recurrence `a(n + k) = ∑_{j<k} cⱼ a(n + j)` puts every shift in the span
of the first `k`, and conversely `k + 1` shifts in a space of dimension `k` are linearly dependent
(Mathlib `linearIndependent_le_span'`), which, after dividing by the last (highest-index) nonzero
coefficient of the dependence, is a recurrence. Coefficient fields: map `P` and `Q` (Mathlib
`Polynomial.coeff_map`). Rescaling: `f(aX) Q(aX) = P(aX)`, and `Q(aX)` keeps the constant
coefficient of `Q`.

**Checks.**
- `f = (1 − X)⁻¹` has the pair `Q = X − X²`, `P = X` with `Q.coeff 0 = 0`; the reduced pair is
  `Q₀ = 1 − X`, `P = 1`.
- Negative control: dropping `Q ≠ 0` would make every series rational, with `P = Q = 0`.
- The shifts of `(1 − 2X)⁻¹` are all multiples of it (a one-dimensional span); the shifts of
  `exp ℚ` are `∑ Xⁿ/(n + m)!`, `m ≥ 0`, and are linearly independent, as
  ClassicalArithmeticCompletion §2.26 shows that `exp ℚ` is not rational.

*Needs:* ClassicalArithmeticCompletion §2.26; Mathlib `linearIndependent_le_span'`,
`PowerSeries.rescale`.

### 2.2 Hadamard products of rational series

- **Closure** (`Sequences.IsRational.hadamard`): over every field, the Hadamard product of two
  rational series is rational [EC1, Proposition 4.2.5, p. 471, over `ℂ`; La, Theorem 2.4,
  p. 24].

*Proof route.* Stanley's proof writes the coefficients as quasi-polynomials over `ℂ`; over a
general field use 2.1 instead. The `m`-th shift of `hadamard f g` is the Hadamard product of the
`m`-th shifts of `f` and `g`, so the shifts of `hadamard f g` lie in the image of the product of
the two finite-dimensional shift spans under `PowerSeries.hadamardBilin` (Mathlib
`Submodule.map₂`), which is finite-dimensional.

**Checks.**
- With the Fibonacci numbers `Fₙ`, `∑ Fₙ² Xⁿ = X(1 − X)/((1 + X)(1 − 3X + X²))`, checked
  through `X¹³`; the denominator has degree `3 ≤ 2 · 2`.
- `hadamard (1 − 2X)⁻¹ (1 − 3X)⁻¹ = (1 − 6X)⁻¹` (1.1).

*Needs:* 1.1, 2.1.

### 2.3 Rational series in several variables

`K` is a field and `σ` any type of variables.

- **Definition** (`MvPowerSeries.IsRational`): `F` is rational if `Q * F = P` for polynomials
  `P, Q : MvPolynomial σ K` with `Q ≠ 0` [EC2, Theorem 6.3.3, p. 195: `F ∈ K[[s, t]] ∩ K(s, t)`].
- **Polynomials** (`MvPowerSeries.isRational_coe`).
- **Ring operations** (`MvPowerSeries.IsRational.add`, `MvPowerSeries.IsRational.neg`,
  `MvPowerSeries.IsRational.mul`).
- **Inverse** (`MvPowerSeries.IsRational.inv`): Mathlib's inverse of a rational series is
  rational, with the junk value `0` when the constant coefficient vanishes.
- **One variable** (`MvPowerSeries.isRational_toMvPowerSeries_iff`): `f.toMvPowerSeries i` is
  rational iff `Sequences.IsRational f`.

Hence the rational series form a subring of `MvPowerSeries σ K` containing the polynomials; this
is stated in prose.

*Proof route.* Sums and products: common denominator `Q₁ * Q₂`, nonzero since `MvPolynomial σ K` is
a domain. Inverse: if `Q F = P` and `F` is a unit, then `P F⁻¹ = Q` and `P ≠ 0`, since `P = 0`
would force `Q = 0`. One variable: polynomials in `X` map to polynomials in `X i`
(`MvPolynomial.rename`); conversely, if `Q f(X i) = P`, take a monomial `μ` in the variables other
than `i` at which `Q` has a nonzero part `Q_μ ∈ K[X i]`; comparing the parts at `μ` gives
`Q_μ f = P_μ`, and 2.1 applies.

**Checks.**
- `(1 − x − y)⁻¹`, `(1 − x − y − x y)⁻¹` and `(1 − x y)⁻¹` are rational.
- `exp(x)` is not rational in two variables, by the one-variable item and
  ClassicalArithmeticCompletion §2.26.
- Negative control: without `Q ≠ 0` every series is rational.

*Needs:* 2.1; Mathlib `MvPolynomial`, `MvPowerSeries.inv_eq_zero`.

### Dependencies

Layer 1; ClassicalArithmeticCompletion §2.26.

## Layer 3: algebraic series

### 3.1 Closure properties of algebraic series

`K` is a field. That the algebraic series form a subring of `K⟦X⟧` containing the rational series
[EC2, Definition 6.1.1, p. 174, and p. 176] is Mathlib's `Subalgebra.algebraicClosure K[X] K⟦X⟧`
together with the first item below.

- **Rational series** (`Sequences.IsRational.isAlgebraic`): a rational series is algebraic, of
  degree one [EC2, p. 174].
- **Rescaling** (`PowerSeries.isAlgebraic_rescale`): `rescale a g` is algebraic for every `a`.
- **Inverse** (`PowerSeries.isAlgebraic_inv`): `g⁻¹` is algebraic, with Mathlib's junk value `0`
  when `constantCoeff g = 0` [KP, Theorem 6.3(2), p. 124].
- **Substitution** (`PowerSeries.isAlgebraic_subst`): if `g` and `h` are algebraic and
  `constantCoeff h = 0`, then `g.subst h` is algebraic [KP, Theorem 6.3(5), p. 124].
- **Derivative** (`PowerSeries.isAlgebraic_derivative`): in characteristic `0`, `d⁄dX g` is
  algebraic [EC2, (6.12), p. 183; KP, Theorem 6.3(1), p. 124].
- **Coefficient fields** (`PowerSeries.isAlgebraic_map_algebraMap_iff`): for an algebraic field
  extension `L/K`, `map (algebraMap K L) g` is algebraic over `L[X]` iff `g` is algebraic over
  `K[X]` [EC2, proof of Theorem 6.3.3, p. 195].

*Proof route.* Rational: `f * Q = P` gives the polynomial `Q • Y − P` in `K[X][Y]`, nonzero as
`Q ≠ 0`. Rescaling: for `a ≠ 0`, transport `P(X, g) = 0` along `rescale a` and
`Polynomial.compRingHom (C a * X)` (Mathlib `IsAlgebraic.ringHom_of_comp_eq`); for `a = 0`,
`rescale 0 g` is a constant. Inverse: if `constantCoeff g = 0` the inverse is `0`; otherwise
`P(X, g) = 0` with `P` of degree `d` gives `Pʳᵉᵛ(X, g⁻¹) = 0` for the reverse `Polynomial.reverse`,
nonzero since the leading coefficient of `P` is its constant coefficient. Substitution:
`PowerSeries.subst h` is a `K`-algebra homomorphism (Mathlib `PowerSeries.substAlgHom`), so
`∑ pᵢ(h) Yⁱ` vanishes at `g.subst h`; its coefficients `pᵢ(h)` are algebraic (Mathlib
`Subalgebra.algebraicClosure`), and it is nonzero because a nonzero `h` with zero constant term
is transcendental over `K` (Mathlib `Transcendental.of_not_isUnit`), while `h = 0` gives a
constant; so `g.subst h` is algebraic over the algebraic series and hence over `K[X]` (Mathlib
`IsAlgebraic.restrictScalars`). Derivative: take `P` of least degree in `Y`; in characteristic `0`
`P_Y(X, g) ≠ 0`, and differentiating `P(X, g) = 0` (Mathlib `PowerSeries.derivative_subst` for
polynomials, `Polynomial.derivative`) gives `P_Y(X, g) · g′ = −P_X(X, g)`, so `g′` lies in the
fraction field of the algebraic series and, multiplied by the nonzero algebraic `P_Y(X, g)`, in
the subalgebra; dividing in the domain `K⟦X⟧` by an algebraic nonzero element preserves
algebraicity (the inverse item). Coefficient fields: forward by mapping the
polynomial; backward since `L[X]` is integral over `K[X]` (Mathlib `Algebra.IsIntegral`,
`IsAlgebraic.restrictScalars_of_isIntegral`) and `PowerSeries.map (algebraMap K L)` is an
injective `K[X]`-algebra homomorphism (Mathlib `isAlgebraic_algHom_iff`).

**Checks.**
- The Catalan series `C = ∑ Cₙ Xⁿ` satisfies `X C² − C + 1 = 0`, and `B = ∑ C(2n, n) Xⁿ`
  satisfies `(1 − 4X) B² = 1`; both checked through `X¹³`.
- `1/C = 1 − X C` (inverse) and `B′ = 2B/(1 − 4X)` (derivative), checked through `X¹³`.
- The Motzkin series `M = ∑ Mₙ Xⁿ = (1, 1, 2, 4, 9, 21, 51, …)` equals `C(X²/(1 − X)²)/(1 − X)`,
  a substitution of `h = X²/(1 − X)²` with `h(0) = 0`, and satisfies `X² M² + (X − 1) M + 1 = 0`.
- `rescale 0 B = 1` is algebraic, so the rescaling item needs no `a ≠ 0`.

*Needs:* 2.1; Mathlib `Subalgebra.algebraicClosure`, `IsAlgebraic.ringHom_of_comp_eq`,
`Polynomial.compRingHom`, `Polynomial.derivative`,
`Polynomial.reverse`, `PowerSeries.substAlgHom`, `Transcendental.of_not_isUnit`,
`IsAlgebraic.restrictScalars`, `IsAlgebraic.restrictScalars_of_isIntegral`,
`isAlgebraic_algHom_iff`, `PowerSeries.derivative_subst`; ClassicalArithmeticCompletion §2.26.

### Dependencies

Layer 2; ClassicalArithmeticCompletion §2.26.

## Layer 4: algebraic Hadamard products and diagonals

### 4.1 Rational times algebraic

- **Binomial identity** (`PowerSeries.factorial_smul_hadamard_mk_choose`): over every
  commutative ring, `m! · hadamard (∑ₙ C(m + n, m) aⁿ Xⁿ) g = (d⁄dX)ᵐ (Xᵐ · g(aX))`.
- **Rational ⊙ algebraic** (`Sequences.IsRational.isAlgebraic_hadamard`): over a field of
  characteristic `0`, the Hadamard product of a rational series and an algebraic series is
  algebraic [EC2, Proposition 6.1.11, p. 182; La, Theorem 4.15, p. 57].

*Proof route.* The binomial identity compares the coefficient of `Xⁿ`: `Xᵐ g(aX)` has
`aⁿ bₙ` at `Xⁿ⁺ᵐ`, and `(d⁄dX)ᵐ` multiplies it by `(n + 1) ⋯ (n + m) = m! C(m + n, m)`
(Mathlib `PowerSeries.coeff_iterate_derivative`). For the theorem, pass to an algebraic closure
`L` of `K` (Mathlib `AlgebraicClosure`); rationality maps to `L` (2.1) and the Hadamard product
commutes with the map (1.1), so by 3.1 (coefficient fields) it suffices to work over `L`. Induct
on the degree of a denominator `Q ≠ 0` (2.1). If `Q` has no root other than `0`, `Q = c Xᵏ` and
`f` is a polynomial, and `hadamard f g` is a polynomial. Otherwise split off the full power
`(X − β)ᵐ` at a root `β ≠ 0` (Mathlib `Polynomial.pow_mul_divByMonic_rootMultiplicity_eq`); by
Bézout for the coprime factors, `f` is a sum of a series with denominator of smaller degree and a
`K`-combination of the series `(1 − β⁻¹X)^{−j−1} = ∑ C(j + n, j) β⁻ⁿ Xⁿ`, `j < m`, plus a
polynomial. The binomial identity, divided by `j!` (characteristic `0`), writes the Hadamard
product of the latter with `g` through rescaling, multiplication by `Xʲ` and differentiation,
which preserve algebraicity (3.1).

**Checks.**
- `hadamard (1 − 2X)⁻¹ C = C(2X)`, which satisfies `2X y² − y + 1 = 0`.
- `hadamard (1 − X)⁻² C = (X C)′`, the series `∑ (n + 1) Cₙ Xⁿ`.
- Binomial identity at `m = 2`, `a = 3`, `g = C`: `2 · ∑ C(n + 2, 2) 3ⁿ Cₙ Xⁿ = (X² C(3X))″`,
  checked through `X¹³`; at `m = 0` it is `hadamard (mk (3 ^ ·)) g = rescale 3 g` (1.1).

*Needs:* 1.1, 2.1, 3.1; Mathlib `AlgebraicClosure`, `IsAlgClosed`,
`Polynomial.pow_mul_divByMonic_rootMultiplicity_eq`, `PowerSeries.coeff_iterate_derivative`.

### 4.2 Diagonals of bivariate rational series

- **Diagonal theorem** (`MvPowerSeries.IsRational.isAlgebraic_diagonal`): over every field `K`,
  the diagonal of a rational series in two variables is algebraic [EC2, Theorem 6.3.3, p. 195;
  Me, Proposition 3.7, p. 103].

*Proof route.* Stanley proves the theorem in characteristic `0` with Puiseux series and remarks that
it holds over every field; the route here replaces Puiseux's theorem by Weierstrass preparation over
the complete local ring `A = K⟦t⟧`, which holds in every characteristic. Let `Q F = P` with `Q ≠ 0`.
If `y ∣ Q`, write `Q = y Q′`; then `y` divides `P = y (Q′ F)` in `K⟦x, y⟧`, hence in
`MvPolynomial (Fin 2) K` by comparing coefficients, and cancelling the non-zero-divisor `y` gives
`Q′ F = P / y`; repeating, one may assume `y ∤ Q`. Read `F` as a series in `s` whose coefficients
are series in `t` (Tau Ceti `PowerSeries.swap` exchanges the two variables of `K⟦X⟧⟦X⟧`). The
substitution `x = s`, `y = t/s` turns monomials `xⁱ yʲ` into `tʲ sⁱ⁻ʲ`, and `diagonal F` is the
coefficient of `s⁰`. Multiplying by `sᵈ`, `d` the degree of `Q` in `y`, `Q` becomes a polynomial
`R ∈ A[s]` with `R(s, 0) = sᵈ Q(s, 0) ≠ 0` since `y ∤ Q`, and `G · R = N` for the transformed series
`G` and a polynomial `N`. Weierstrass preparation (Mathlib
`PowerSeries.exists_isWeierstrassFactorization`, for `A` with Mathlib's `IsAdicComplete` instance at
`Ideal.span {X}` and `PowerSeries.maximalIdeal_eq_span_X`) writes `R = g h` with `g` distinguished
of degree `k` and `h` a unit of `A⟦s⟧`; Weierstrass division
(`PowerSeries.IsWeierstrassDivisorAt.isWeierstrassDivisionAt_div_mod`) writes `N h⁻¹ = g q + r` with
`deg r < k`. The quotient `r/g` has an expansion in negative powers of `s` only, since the lower
coefficients of `g` lie in `t A`; comparing coefficients on and below the diagonal gives
`diagonal F = q(0, t)`. The coefficients of the monic factor `g` of `R` are integral over the
algebraic series in `t` (Mathlib `Polynomial.Monic`, integral closure of a monic factor), hence
algebraic, and so are those of `h = R/g`. Finally `g` and `h` are coprime over the fraction field of
the algebraic series, and solving `N = g α + r h` there shows `q(0, t) h(0, t) = α(0, t)` with
`α(0, t)` and `h(0, t) ≠ 0` algebraic, so `q(0, t)` is algebraic (3.1, inverse).

**Checks.**
- `diagonal (1 − x − y)⁻¹ = ∑ C(2n, n) Xⁿ = (1 − 4X)^{−1/2}`, which satisfies
  `(1 − 4X) y² = 1` [EC2, Example 6.3.2, pp. 194–195].
- `diagonal (1 − x − y − x y)⁻¹` is the central Delannoy series `1, 3, 13, 63, 321, …`, equal to
  `(1 − 6X + X²)^{−1/2}`, which satisfies `(1 − 6X + X²) y² = 1`; checked through `X¹³`.
- `diagonal (1 − x y)⁻¹ = (1 − X)⁻¹`, a rational diagonal.
- Characteristic `2`: over `ZMod 2`, `C(2n, n)` is even for `n ≥ 1`, so
  `diagonal (1 − x − y)⁻¹ = 1`. Characteristic `3`: over `ZMod 3` the same diagonal `y` satisfies
  `(1 − X) y² = 1`; checked through `X¹³`.

*Needs:* 1.2, 2.3, 3.1; Mathlib `PowerSeries.exists_isWeierstrassFactorization`,
`PowerSeries.IsWeierstrassDivisorAt.isWeierstrassDivisionAt_div_mod`,
`PowerSeries.maximalIdeal_eq_span_X`, `Subalgebra.algebraicClosure`; Tau Ceti
`PowerSeries.swap`.

### Dependencies

Layers 1–3.

## Layer 5: P-recursive sequences and D-finite series

### 5.1 P-recursive sequences

`k` is a field and `K` a commutative `k`-algebra. A sequence `a : ℕ → K` is P-recursive over `k`
if `∑ i ≤ r, qᵢ(n) a(n + i) = 0` for every `n`, with `qᵢ ∈ k[X]` and `q_r ≠ 0`, the polynomials
evaluated at `(n : k)` [EC2, p. 204, (6.34)].

- **Definition** (`IsPRecursive`). Its body is the right-hand side of Tau Ceti's
  `PowerSeries.isDFinite_iff_pRecursive`, so that `f` is D-finite iff `IsPRecursive k (coeff · f)`
  by that theorem [EC2, Proposition 6.4.3, p. 204]; this equivalence is consumed, not restated.
- **Termwise products** (`IsPRecursive.mul`): `a * b` is P-recursive when `a` and `b` are
  [EC2, Theorem 6.4.12, p. 210].
- **Shifts** (`isPRecursive_shift_iff`): `n ↦ a(n + 1)` is P-recursive iff `a` is.
- **Tails** (`IsPRecursive.congr_eventuallyEq`): a sequence that agrees with a P-recursive
  sequence for large `n` is P-recursive [EC2, Proposition 6.4.5, p. 205].
- **Partial sums** (`IsPRecursive.sum_range`): `n ↦ ∑ j ≤ n, a j` is P-recursive.
- **Positive characteristic** (`isPRecursive_of_charP`): if `k` has characteristic `p`, every
  sequence is P-recursive.

Sums, negation and multiplication by `c : K` are corollaries of Tau Ceti's equivalence with
`PowerSeries.IsDFinite.add`, `PowerSeries.IsDFinite.neg` and `PowerSeries.isDFinite_polynomial`;
they are stated in prose.

*Proof route.* Termwise products: in characteristic `p` by the last
item; in characteristic `0`, by the module form of Stanley's germ argument. Let `k[X]` act on
`ℕ → K` by `(p • u)(n) = p(n) u(n)`. If `a` is P-recursive with leading coefficient `q_r`, then by
induction on `m` there is a nonzero `ρ` with `ρ • a(· + m)` in the `k[X]`-span of
`a, a(· + 1), …, a(· + r − 1)`, a shift turning `p` into `p(X + 1)` (Mathlib
`Polynomial.taylor`). Then `ρ • (a b)(· + m)` lies in the span of the `r s` products
`a(· + i) b(· + j)`, `i < r`, `j < s`; so `rs + 1` of the shifts of `a b` are linearly
dependent over `k[X]` (Mathlib `linearIndependent_le_span'`, Tau Ceti
`Submodule.exists_smul_mem_of_forall_exists_smul_mem`), and dropping vanishing leading terms gives
a recurrence with nonzero leading coefficient. Shifts: forward, replace `qᵢ` by `qᵢ(X + 1)`;
backward, from a recurrence `∑ qᵢ(n) a(n + 1 + i) = 0` form `∑ X qᵢ(X − 1)` at index shift one,
which vanishes at `n = 0` because of the factor `n`. Tails: if `a = b` from `N` on, multiply the
recurrence by `∏_{j<N} (X − j)`, which vanishes at every `n < N` [EC2, proof of Proposition
6.4.5, p. 205]. Partial sums: the generating function is the product of `mk a` with
`mk 1 = (1 − X)⁻¹`, D-finite by Tau Ceti's `PowerSeries.isDFinite_mk_pow` and
`PowerSeries.IsDFinite.mul`. Positive characteristic:
take `r = 0` and `q₀ = Xᵖ − X`, which vanishes at every `(n : k)` by Fermat's little theorem in
the prime field (Mathlib `ZMod.pow_card`).

**Checks.**
- Catalan numbers: `(n + 2) Cₙ₊₁ − (4n + 2) Cₙ = 0`; their squares:
  `(n + 2)² a(n + 1) − (4n + 2)² a(n) = 0`; the shift `b(n) = Cₙ₊₁`:
  `(n + 3) b(n + 1) − (4n + 6) b(n) = 0`. Checked for `n < 13`.
- Harmonic numbers with `H₀ = 0`: `(n + 2) Hₙ₊₂ − (2n + 3) Hₙ₊₁ + (n + 1) Hₙ = 0`, checked
  exactly for `n < 14`.
- `n!` is P-recursive: `a(n + 1) − (n + 1) a(n) = 0` [EC2, Example 6.4.4(a), p. 205].
- Negative control (the leading coefficient): without `q_r ≠ 0` the family `q = 0` would make
  every sequence P-recursive.
- Negative control (the characteristic): the indicator `a` of the powers of `2` is not
  P-recursive over `ℚ`. Beyond the finitely many roots of `q_r` in `ℕ`, `r` consecutive zeros of
  `a` force all later terms to vanish, and `a` has arbitrarily long runs of zeros followed by a
  `1` (e.g. `a(n) = 0` for `513 ≤ n ≤ 1023` and `a(1024) = 1`). Over `ZMod 2` the same sequence
  is P-recursive with `q₀ = X² − X`.

*Needs:* Tau Ceti `PowerSeries.isDFinite_iff_pRecursive`, `PowerSeries.IsDFinite.add`,
`PowerSeries.IsDFinite.neg`, `PowerSeries.IsDFinite.mul`, `PowerSeries.isDFinite_mk_pow`,
`PowerSeries.isDFinite_polynomial`, `Submodule.exists_smul_mem_of_forall_exists_smul_mem`;
Mathlib `Polynomial.taylor`, `linearIndependent_le_span'`, `ZMod.pow_card`.

### 5.2 D-finite series: characteristic p, integration, the subalgebra and orders

`k` is a field and `K` a commutative `k`-algebra.

- **Positive characteristic** (`PowerSeries.isDFinite_of_charP`): if `k` has characteristic `p`,
  every `f : K⟦X⟧` is D-finite over `k`, since `(d⁄dX)^[p] f = 0` [EC2, Note after Theorem 6.4.6,
  p. 206].
- **Integration** (`PowerSeries.IsDFinite.of_derivative`): if `d⁄dX f` is D-finite, so is `f`
  [FS, Theorem B.2, p. 749; Me, Proposition 2.15(3), p. 61].
- **Subalgebra** (`PowerSeries.dfiniteSubalgebra`, `PowerSeries.mem_dfiniteSubalgebra`): the
  D-finite series form a `k`-subalgebra of `K⟦X⟧` [EC2, Theorem 6.4.9, p. 207].
- **Order of a sum** (`PowerSeries.IsDFinite.dfiniteOrder_add_le`): for D-finite `f` and `g`,
  `dfiniteOrder k (f + g) ≤ dfiniteOrder k f + dfiniteOrder k g` [Me, Proposition 2.15(2),
  p. 61].
- **Order of a product** (`PowerSeries.IsDFinite.dfiniteOrder_mul_le`): for D-finite `f` and `g`,
  `dfiniteOrder k (f * g) ≤ dfiniteOrder k f * dfiniteOrder k g` [Me, Proposition 2.15(1),
  p. 61].

The multiples `C c * f`, `c : K`, of a D-finite series are D-finite by Tau Ceti's
`PowerSeries.isDFinite_polynomial` and `PowerSeries.IsDFinite.mul`; this is stated in prose.

*Proof route.* Positive characteristic: by Mathlib `PowerSeries.coeff_iterate_derivative` the
`n`-th coefficient of `(d⁄dX)^[p] f` is `(n + 1).ascFactorial p` times `aₙ₊ₚ`, and `p! ∣` that
ascending factorial (Mathlib `Nat.factorial_dvd_ascFactorial`), while `(p : K) = 0`; the equation
of order `p` with coefficients `0, …, 0, 1` witnesses D-finiteness. Integration: shift an
equation for `f′` by one order, putting `0` in front. Subalgebra: Tau Ceti's
`PowerSeries.IsDFinite.add`, `PowerSeries.IsDFinite.mul` and `PowerSeries.isDFinite_algebraMap`.
Orders: let `r` and `s` be the minimal orders (Tau Ceti
`PowerSeries.IsDFinite.exists_minimal_equation`). Every derivative of `f` has a nonzero
`k[X]`-multiple in the span of `f, …, f⁽ʳ⁻¹⁾` (induction with Tau Ceti
`PowerSeries.smul_derivative_mem`), and likewise for `g`; so the first `r + s + 1` derivatives of
`f + g`, after a common nonzero multiplier, lie in a module generated by `r + s` elements, and the
first `rs + 1` derivatives of `f g` (Leibniz rule) in one generated by the `r s` products
`f⁽ⁱ⁾ g⁽ʲ⁾`. Such families are linearly dependent (Mathlib `linearIndependent_le_span'`); the last
nonzero coefficient of the dependence gives an equation of order at most `r + s`, respectively
`r s`, and Tau Ceti's `PowerSeries.dfiniteOrder_le` concludes.

**Checks.**
- Over `ZMod 2`, `∑ X^(2ⁿ)` is D-finite (`(d⁄dX)^[2]` kills every series), whereas over `ℚ` it
  is not, by the negative control of 5.1.
- `p ∣ (n + 1)(n + 2) ⋯ (n + p)` for `p ∈ {2, 3, 5, 7}` and `n < 200`.
- `exp ℚ` belongs to `dfiniteSubalgebra ℚ ℚ`.
- Negative control (the base field): `∑ X^(2ⁿ)` does not belong to `dfiniteSubalgebra ℚ ℚ` (5.1),
  while its image over `ZMod 2` belongs to `dfiniteSubalgebra (ZMod 2) (ZMod 2)`.
- `(1 − X)⁻¹ * exp ℚ` belongs to `dfiniteSubalgebra ℚ ℚ`, being a product of members; it
  satisfies `(1 − X) y′ − (2 − X) y = 0`.
- The sum bound is attained: `eˣ` and `e²ˣ` have order `1`, and `y = eˣ + e²ˣ` satisfies
  `y″ − 3y′ + 2y = 0` but no equation of order `1`, since `y′/y = (1 + 2eˣ)/(1 + eˣ)` is not
  rational.
- The product bound at order one: `y = eˣ/(1 − X)` satisfies `(1 − X) y′ − (2 − X) y = 0`.

*Needs:* Tau Ceti `PowerSeries.IsDFinite`, `PowerSeries.IsDFinite.add`,
`PowerSeries.IsDFinite.mul`, `PowerSeries.isDFinite_algebraMap`,
`PowerSeries.IsDFinite.exists_minimal_equation`, `PowerSeries.dfiniteOrder_le`,
`PowerSeries.smul_derivative_mem`; Mathlib `PowerSeries.coeff_iterate_derivative`,
`Nat.factorial_dvd_ascFactorial`, `linearIndependent_le_span'`.

### Dependencies

Tau Ceti D-finite series; Mathlib. Layer 5 does not use Layers 1–4.

## Layer 6: closure theorems for D-finite series

### 6.1 Hadamard products

- **Hadamard closure** (`PowerSeries.IsDFinite.hadamard`): for a field `k` and a commutative
  `k`-algebra `K`, the Hadamard product of two series D-finite over `k` is D-finite over `k`
  [EC2, Theorem 6.4.12, p. 210; FS, Theorem B.2, p. 749; La, Theorem 4.17, p. 57].

Consequently `dfiniteSubalgebra k K` is closed under Hadamard products, and `rescale a f`, for
`a : k`, is D-finite when `f` is, as the Hadamard product with `∑ aⁿ Xⁿ` (1.1; Tau Ceti's
`PowerSeries.isDFinite_mk_pow`); both are stated in prose.

*Proof route.* `coeff_hadamard` (1.1), Tau Ceti's `PowerSeries.isDFinite_iff_pRecursive` and
`IsPRecursive.mul` (5.1).

**Checks.**
- `hadamard (exp ℚ) (exp ℚ) = ∑ Xⁿ/(n!)²` satisfies `X y″ + y′ − y = 0`: its coefficients obey
  `(n + 1)² a(n + 1) − a(n) = 0`, checked exactly for `n < 14`.
- `hadamard C C = ∑ Cₙ² Xⁿ` is D-finite, with the recurrence of the Checks of 5.1.

*Needs:* 1.1, 5.1.

### 6.2 Algebraic series are D-finite

`K` is a field.

- **Algebraic implies D-finite** (`PowerSeries.isDFinite_of_isAlgebraic`): every algebraic
  series over `K` is D-finite over `K` [EC2, Theorem 6.4.6, p. 205, characteristic `0`, and the
  Note on p. 206 for characteristic `p`; FS, Note B.12, p. 749].
- **Order bound** (`PowerSeries.dfiniteOrder_le_natDegree`): in characteristic `0`, if
  `aeval f P = 0` for a nonzero `P ∈ K[X][Y]`, then `dfiniteOrder K f ≤ P.natDegree`
  [EC2, Theorem 6.4.6, p. 205; Me, Proposition 2.14, p. 60].

Hence rational series are D-finite (3.1); this is stated in prose.

*Proof route.* In characteristic `p` by 5.2. In characteristic `0`, take `P` of least degree
`d ≤ P.natDegree` in `Y`; as in the derivative item of 3.1, `P_Y(X, f) ≠ 0` and
`P_Y(X, f) f′ ∈ K[X][f]`, so `f′` has a nonzero `K[X]`-multiple in `K[X][f]`. Using
`P(X, f) = 0`, every element of `K[X][f]` has a nonzero multiple in the `K[X]`-span of
`1, f, …, f^(d−1)`, and the series with a nonzero multiple in that span form a `K[X]`-submodule
stable under differentiation (Tau Ceti `PowerSeries.smul_derivative_mem`). So every derivative of
`f` has a nonzero multiple in a module generated by `d` elements; Tau Ceti's criterion
`PowerSeries.isDFinite_iff_exists_smul_iterate_mem_span` gives D-finiteness, and the linear
dependence of `f, f′, …, f⁽ᵈ⁾` (Mathlib `linearIndependent_le_span'`) gives an equation of order
at most `d`, so Tau Ceti's `PowerSeries.dfiniteOrder_le` gives the bound.

**Checks.**
- The Catalan series has degree `2` and satisfies `X(1 − 4X) C″ + (2 − 10X) C′ − 2C = 0`, and its
  order is exactly `2`: `C′/C = a + b √(1 − 4X)` with `a, b ∈ ℚ(X)` and
  `b = −1/(2X(4X − 1)) ≠ 0`, so `C′/C` is not rational and no equation of order `1` exists. The
  bound is attained.
- `B = (1 − 4X)^{−1/2}` has degree `2` and order `1`: `(1 − 4X) B′ − 2B = 0`.
- The inhomogeneous equation `X(1 − 4X) C′ + (1 − 2X) C = 1` has order `1 = d − 1`
  [EC2, Theorem 6.4.6, p. 205]; differentiating once gives the homogeneous equation above.

*Needs:* 3.1, 5.2; Tau Ceti `PowerSeries.isDFinite_iff_exists_smul_iterate_mem_span`,
`PowerSeries.smul_derivative_mem`, `PowerSeries.dfiniteOrder_le`; Mathlib
`linearIndependent_le_span'`.

### 6.3 Algebraic substitution

- **Substitution** (`PowerSeries.IsDFinite.subst`): over every field `K`, if `f` is D-finite and
  `g` is algebraic with `constantCoeff g = 0`, then `f.subst g` is D-finite
  [EC2, Theorem 6.4.10, p. 208; FS, Theorem B.2, p. 749; Me, Proposition 2.15(4), p. 61].

*Proof route.* In characteristic `p` by 5.2. In characteristic `0`, if `g = 0` the result is a
constant. Otherwise, by the chain rule (Mathlib `PowerSeries.derivative_subst`) and induction,
`(f.subst g)⁽ʲ⁾` is a combination of `f⁽ⁱ⁾.subst g`, `i ≤ j`, with coefficients in the ring
`K[X][g, g′, g″, …]`, and by 3.1 (derivative) and 6.2 these coefficients have nonzero
`K[X]`-multiples in `K[X][g]`. An equation `∑ pᵢ f⁽ⁱ⁾ = 0` for `f` becomes
`∑ pᵢ(g) f⁽ⁱ⁾.subst g = 0` after substitution, with `pₙ(g) ≠ 0` algebraic, since a nonzero `g` with
zero constant term is transcendental over `K`. Hence every `f⁽ⁱ⁾.subst g` has a nonzero
`K[X]`-multiple in the `K[X][g]`-span of `f.subst g, …, f⁽ⁿ⁻¹⁾.subst g`, a `K[X]`-module generated
by `d n` elements for `d` the degree of `g`; so do all derivatives of `f.subst g`, and Tau Ceti's
`PowerSeries.isDFinite_iff_exists_smul_iterate_mem_span` concludes.

**Checks.**
- `exp(X/(1 − X))`, the substitution of the rational `X/(1 − X)` into `exp ℚ`, satisfies
  `(1 − X)² y′ − y = 0`.
- `C(X²/(1 − X)²)/(1 − X)`, the Motzkin series of 3.1, is D-finite.
- Negative control (algebraic inner series), over `K = ℂ`: `(1 − X)⁻¹` is D-finite and
  `1 − cos(X)` is D-finite (`y‴ + y′ = 0`) with zero constant term but not algebraic, and the
  substitution is sec, which is not D-finite since it has infinitely many singularities
  [FS, Appendix B.4, p. 748].

*Needs:* 3.1, 5.2, 6.2; Tau Ceti `PowerSeries.isDFinite_iff_exists_smul_iterate_mem_span`;
Mathlib `PowerSeries.derivative_subst`,
`Transcendental.of_not_isUnit`.

### Dependencies

Layers 1, 3 and 5. Layer 6 uses 3.1 and 6.2 but not the algebraicity theorems of Layer 4.

## Downstream consumers

No roadmap on main consumes this one. Its natural consumers are the enumeration of lattice paths
and walks with algebraic or D-finite generating functions, holonomic summation and creative
telescoping (which need closure of P-recursive sequences under products and sums), and the
asymptotics of coefficients of D-finite series at regular singular points.

## Scope and ownership

The roadmap is complete when every target above is a theorem of the `TauCeti` namespace with the
hypotheses stated here, every owned definition has the API its Checks name, and every statement in
`Suggested.lean` is proved.

Owned here:
- the Hadamard product `hadamard` and its API, and the diagonal `MvPowerSeries.diagonal` in any
  finite number of variables with its API (Layer 1);
- rationality with arbitrary denominators and the shift characterization in one variable, the
  closure of rational series under rescaling, coefficient maps and Hadamard products, and rational
  series in several variables, `MvPowerSeries.IsRational`, with their subring and inverses
  (Layer 2);
- the closure of algebraic series under rescaling, inversion, substitution and differentiation,
  and their invariance under algebraic extension of the coefficient field (Layer 3);
- the algebraicity of rational ⊙ algebraic in characteristic `0`, and of diagonals of bivariate
  rational series over every field (Layer 4);
- P-recursive sequences `IsPRecursive` with their closure properties, D-finiteness in positive
  characteristic, closure under integration, the subalgebra `dfiniteSubalgebra` and the order
  bounds for sums and products (Layer 5);
- closure of D-finite series under Hadamard products and algebraic substitution, D-finiteness of
  algebraic series and the order bound by the degree (Layer 6).

Prose targets, each a one-line consequence of named targets or of Tau Ceti: the equivalence of
D-finiteness with `IsPRecursive` of the coefficients, which is Tau Ceti's
`PowerSeries.isDFinite_iff_pRecursive` (5.1); sums, negation and scalar multiples of P-recursive
sequences and of D-finite series (5.1, 5.2); the subring of rational series in several variables
(2.3); the closure of `dfiniteSubalgebra` under Hadamard products and the rescaling of D-finite
series (6.1); and the D-finiteness of rational series (6.2).

Consumed, not restated:
- [ClassicalArithmeticCompletion](../ClassicalArithmeticCompletion/README.md) §2.26: the
  predicate `Sequences.IsRational`, the subring of rational series, inversion, the rational-function
  characterization, and rationality as linear generation of the coefficients.
- Tau Ceti: `PowerSeries.IsDFinite` with the equivalence with polynomial recurrences, closure
  under sums, negation, products and differentiation, polynomials, the exponential and geometric
  series, the finite-rank criterion, the tower property, and the minimal order
  `PowerSeries.dfiniteOrder`.
- Mathlib: algebraic elements over a domain (`Subalgebra.algebraicClosure`) and the Weierstrass
  preparation and division theorems.

Boundaries with neighbouring roadmaps:
- [DiophantineApproximationAndTranscendence](../DiophantineApproximationAndTranscendence/README.md)
  §5.1 owns minimal equations, singular and apparent singular points of D-finite series and the
  analytic solution theory of linear systems, and §§5.2–5.3 E- and G-functions; this roadmap
  states no analytic property of D-finite series.
- [DiophantineApproximationAndTranscendencePartII][dat2]
  §0.4 owns Eisenstein's theorem on the denominators of algebraic series over `ℚ̄`, and §4.1 the
  descent of annihilating operators from `ℚ̄` to `ℚ`; the coefficient-field statement of 3.1
  concerns algebraicity only.
- [ClassicalArithmeticCompletion](../ClassicalArithmeticCompletion/README.md) §§2.34, 2.67–2.68
  own Ore relations and Christol's theorem for algebraic series over finite fields, and §2.59
  closed forms of rational generating functions over `ℂ`; the route of 4.1 does not use closed
  forms.
- The open roadmap AnalyticCombinatoricsSingularityAnalysis treats singularity analysis and lists
  the analytic closure of singular expansions under Hadamard products outside its scope; this
  roadmap's Hadamard products are formal.
- The open roadmap TransferMatrixMethod owns the rational generating functions of transfer
  matrices; 2.2 is a closure theorem for rational series and does not use them.
- Hypergeometric terms, Gosper's and Zeilberger's algorithms and Wilf–Zeilberger pairs, which
  produce P-recursive sequences, are not part of this roadmap.

Boundary in one sentence: a closure, algebraicity or D-finiteness statement about formal power
series under Hadamard products, diagonals, substitution or the passage between the rational,
algebraic and D-finite classes is here, unless it is analytic or specific to finite coefficient
fields.

## Exact supplier contracts

### From [ClassicalArithmeticCompletion](../ClassicalArithmeticCompletion/README.md)

- §2.26, for a field `K`: the predicate `Sequences.IsRational f`, `f * Q = P` with
  `Q.coeff 0 ≠ 0` (copied verbatim in `Suggested.lean`); rational series form a subring of
  `K⟦X⟧` closed under Mathlib's inverse; `∑ aₙ Xⁿ` is rational iff `(aₙ)` is linearly generated,
  with the Check that `exp ℚ` is not rational. Used in 2.1, 2.3, 3.1, 4.1.

### From Tau Ceti

All in `TauCeti/RingTheory/PowerSeries/DFinite/Basic.lean` and `.../DFinite/Order.lean`, for a
field `k` and a commutative `k`-algebra `K`, unless another file is named:
- `PowerSeries.IsDFinite`: `∑ i ≤ n, pᵢ • (d⁄dX)^[i] f = 0` with `pᵢ ∈ k[X]`, `pₙ ≠ 0`. Used
  throughout Layers 5–6.
- `PowerSeries.isDFinite_iff_pRecursive`: D-finite iff `∑ i ≤ r, qᵢ(n) • aₙ₊ᵢ = 0` for all `n`,
  `q_r ≠ 0`, with no characteristic hypothesis. Used in 5.1.
- `PowerSeries.isDFinite_iff_exists_smul_iterate_mem_span`: D-finite iff nonzero `k[X]`-multiples
  of all derivatives lie in a finitely generated submodule. Used in 6.2, 6.3.
- `PowerSeries.IsDFinite.add`, `PowerSeries.IsDFinite.neg`, `PowerSeries.IsDFinite.mul`,
  `PowerSeries.IsDFinite.derivative`: closure under sums, negation, products and
  differentiation. Used in 5.1, 5.2.
- `PowerSeries.isDFinite_polynomial`, `PowerSeries.isDFinite_algebraMap`,
  `PowerSeries.isDFinite_mk_pow`, `PowerSeries.isDFinite_exp`: polynomials over `K` and over `k`,
  the geometric series `∑ (algebraMap k K a)ⁿ Xⁿ`, and `exp K` for a `ℚ`-algebra `K`. Used in
  5.1, 5.2, 6.1.
- `PowerSeries.dfiniteOrder`, `PowerSeries.dfiniteOrder_le`,
  `PowerSeries.IsDFinite.exists_minimal_equation`: the least order (junk `0` off D-finite
  series), its minimality and an equation of that order. Used in 5.2, 6.2.
- `PowerSeries.smul_derivative_mem` (`TauCeti/RingTheory/PowerSeries/Derivative.lean`): a
  `k[X]`-submodule stable under `p • d⁄dX` that contains `r • x` contains `(p r²) • x′`. Used in
  5.2, 6.2.
- `Submodule.exists_smul_mem_of_forall_exists_smul_mem`
  (`TauCeti/Algebra/Module/Torsion/Basic.lean`): a common nonzero multiplier for finitely many
  elements with nonzero multiples in a submodule. Used in 5.1.
- `PowerSeries.swap` (`TauCeti/RingTheory/PowerSeries/Swap.lean`): the exchange of the two
  variables of `R⟦X⟧⟦X⟧`. Used in 4.2.

### From Mathlib

- Series: `PowerSeries.mk`, `PowerSeries.rescale`, `PowerSeries.map`,
  `PowerSeries.coeff_derivative`, `PowerSeries.coeff_iterate_derivative`,
  `PowerSeries.derivative_subst` (the chain rule for `PowerSeries.subst` under
  `PowerSeries.HasSubst`), `PowerSeries.substAlgHom`, `PowerSeries.toMvPowerSeries`,
  `PowerSeries.algebraPolynomial`, `PowerSeries.inv_eq_zero`, `MvPowerSeries.inv_eq_zero`,
  `MvPowerSeries.coeff_mul`. Used in Layers 1–3 and 5–6.
- Algebraic elements: `IsAlgebraic`, `Subalgebra.algebraicClosure` (for a domain `R`, the
  elements of an `R`-algebra algebraic over `R`), `IsAlgebraic.ringHom_of_comp_eq`,
  `IsAlgebraic.restrictScalars`, `IsAlgebraic.restrictScalars_of_isIntegral`,
  `isAlgebraic_algHom_iff`, `Transcendental.of_not_isUnit` (a nonzero non-unit of a domain is
  transcendental over a field), `AlgebraicClosure`, `IsAlgClosed`. Used in Layers 3–4 and 6.
- Polynomials: `Polynomial.reverse`, `Polynomial.taylor`, `Polynomial.compRingHom`,
  `Polynomial.derivative`,
  `Polynomial.pow_mul_divByMonic_rootMultiplicity_eq`. Used in 3.1, 4.1, 5.1.
- Weierstrass theory over a complete local ring:
  `PowerSeries.exists_isWeierstrassFactorization`,
  `PowerSeries.IsWeierstrassDivisorAt.isWeierstrassDivisionAt_div_mod`, with
  `PowerSeries.maximalIdeal_eq_span_X` and the `IsAdicComplete` instance of `R⟦X⟧` at
  `Ideal.span {X}`. Used in 4.2.
- Linear algebra and arithmetic: `linearIndependent_le_span'` (an independent family in the span
  of a finite set has at most its cardinality), `Nat.factorial_dvd_ascFactorial`,
  `ZMod.pow_card`. Used in 2.1, 5.1, 5.2, 6.2.

## Beyond this roadmap

- **Positive characteristic.** Over a field of characteristic `p > 0` the Hadamard product of two
  algebraic series, in any number of variables, is algebraic, and so is the diagonal of an
  algebraic series [EC2, Exercise 6.11, p. 234]; 4.1 is stated in characteristic `0`.
- **Non-algebraic Hadamard products.** `∑ C(2n, n)² Xⁿ`, the Hadamard square of
  `(1 − 4X)^{−1/2}`, is not algebraic [EC2, p. 182; La, p. 57]; its proof needs the asymptotics of
  coefficients of algebraic series.
- **Diagonals in more variables.** The diagonal of a rational series in three or more variables
  is D-finite but need not be algebraic (Lipshitz; [EC2, Exercise 6.3, p. 233, for
  `∑ (3n)!/(n!)³ Xⁿ`]); the converse of 4.2, that every algebraic series is the diagonal of a
  bivariate rational series, is due to Furstenberg (H. Furstenberg, *Algebraic functions over
  finite fields*).
- **Multivariate D-finiteness** in Lipshitz's sense and the closure of D-finite series under
  inverses `1/H` when `H′/H` is algebraic [Me, Proposition 2.15(6), p. 61].

## Prior formalization

- [lean-COMB](https://github.com/bjbraams/lean-COMB) (Apache-2.0), by the author of this roadmap, at commit
  8341dcc, proves without `sorry` the principal theorems of Layers 1, 2, 4 and 6
  in a form written to the statements of its own gap list, not to this roadmap.
  - COMB/DFinite/Hadamard.lean: COMB.PowerSeries.hadamard, COMB.PowerSeries.hadamardBilin, the
    backward shift COMB.PowerSeries.divX, COMB.PowerSeries.hadamard_mk_pow, and
    COMB.MvPowerSeries.diagonal for two variables only.
  - COMB/DFinite/Rational.lean: COMB.PowerSeries.IsRational with an arbitrary nonzero
    denominator, where this roadmap consumes the predicate of ClassicalArithmeticCompletion
    §2.26 with `Q(0) ≠ 0` and proves the equivalence (2.1);
    COMB.PowerSeries.isRational_iff_finiteDimensional through iterated backward shifts;
    COMB.PowerSeries.IsRational.hadamard; COMB.PowerSeries.IsRational.isAlgebraic;
    COMB.MvPowerSeries.IsRational, the definition of 2.3 without its API; and
    COMB.MvPowerSeries.IsRational.isAlgebraic_diagonal over every field.
  - COMB/DFinite/RationalHadamard.lean: COMB.PowerSeries.IsRational.isAlgebraic_hadamard in
    characteristic `0`, with COMB.PowerSeries.hadamard_mk_choose_eq (the binomial identity of
    4.1 divided by `m!`, in characteristic `0`), COMB.PowerSeries.isAlgebraic_rescale (for
    `a ≠ 0`), COMB.PowerSeries.isAlgebraic_derivative and
    COMB.PowerSeries.isAlgebraic_of_isAlgebraic_map.
  - COMB/DFinite/Diagonal.lean and COMB/DFinite/IteratedPowerSeries.lean: the Weierstrass route
    of 4.2, with COMB.PowerSeries.isAlgebraic_diag_of_mul_rescaleInner_eq,
    COMB.MvPowerSeries.isAlgebraic_diagonal_of_mul_eq, COMB.PowerSeries.rescaleInner and
    COMB.MvPowerSeries.toIterated.
  - COMB/DFinite/Algebraic.lean: COMB.PowerSeries.isDFinite_of_isAlgebraic in characteristic
    `0`, where 6.2 holds over every field, with the saturation COMB.Submodule.saturation.
  - COMB/DFinite/Closure.lean: COMB.PowerSeries.IsDFinite.hadamard for series over a field `K`
    D-finite over `K`, where 6.1 allows a `k`-algebra `K`, and COMB.PowerSeries.IsDFinite.subst
    in characteristic `0`, where 6.3 holds over every field.

  The library has no P-recursive predicate, no statement for positive characteristic, no
  integration, subalgebra or order bounds (5.2, 6.2), no diagonal in more than two variables, and
  no closure of algebraic series under inversion or substitution.

[dat2]: ../DiophantineApproximationAndTranscendencePartII/README.md

## References

- [EC1] R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University
  Press, 2012. Used: §4.2, Proposition 4.2.5, p. 471.
- [EC2] R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University
  Press, 2024. Used: Definition 6.1.1, p. 174; pp. 175–176; Proposition 6.1.11, p. 182, and
  (6.12), p. 183; Definition 6.3.1, p. 194; Example 6.3.2, pp. 194–195; Theorem 6.3.3, p. 195,
  proof pp. 195–196; the definition (6.34) and Proposition 6.4.3, p. 204; Example 6.4.4,
  Proposition 6.4.5 and Theorem 6.4.6, p. 205; the Note on p. 206; Theorem 6.4.9, p. 207;
  Theorem 6.4.10, p. 208; Theorem 6.4.12, p. 210; Exercise 6.3, p. 233;
  Exercise 6.11, p. 234.
- [FS] P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009.
  Used: Appendix B.4, Definition B.1, p. 748; Theorem B.2 and Note B.12, p. 749.
- [KP] M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer, 2011. Used: Theorem 6.3,
  p. 124.
- [La] S. K. Lando, *Lectures on Generating Functions*, American Mathematical Society, 2003.
  Used: Theorem 2.4, p. 24; Theorems 4.15 and 4.17, p. 57.
- [Me] S. Melczer, *An Invitation to Analytic Combinatorics*, Springer, 2021. Used: Propositions
  2.14, p. 60, and 2.15, p. 61; Proposition 3.7, p. 103.
