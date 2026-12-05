module -- shake: keep-all

public import COMB.LagrangeInversion.Basic
public import COMB.LagrangeInversion.CycleLemma
public import COMB.LagrangeInversion.CycleLemmaWeighted
public import COMB.LagrangeInversion.Existence
public import COMB.LagrangeInversion.General
public import COMB.LagrangeInversion.GoodMatrix
public import COMB.LagrangeInversion.Laurent
public import COMB.LagrangeInversion.LaurentAlgebra
public import COMB.LagrangeInversion.Multivariate
public import COMB.LagrangeInversion.MultivariateExistence
public import COMB.LagrangeInversion.Piola

/-! # Lagrange inversion

The solution of `f = X φ(f)` over a commutative ring; the Lagrange inversion formula in its
residue (Lagrange–Bürmann) form over a field, in its two classical forms over commutative rings
and `ℚ`-algebras, for integer powers and Laurent series (over a field and, when `φ(0)` is a unit,
over a `ℚ`-algebra); the multivariate Lagrange–Good formula; and the cycle lemma with its
weighted consequence for powers of the solution.
-/
