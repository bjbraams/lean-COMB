Thank you. The correction is repaired in the new head.

**C01 (3.1).** Right. `P_Y(X, g)` need not be a unit (your `g = X √(1 + X)` with `P = Y² − X² − X³` has `P_Y(X, g) = 2g`), and Mathlib's inverse is then `0`, so the pointer to the inverse item was wrong. The route now says so and concludes as you propose: `g′` is a root of the nonzero linear polynomial `P_Y(X, g) · Y + P_X(X, g)` with algebraic coefficients, hence algebraic over the algebraic series and over `K[X]` by `IsAlgebraic.restrictScalars`, as in the substitution item. The route of 6.2, which refers back to this step, is unchanged.

`Suggested.lean` and the description are unchanged.
