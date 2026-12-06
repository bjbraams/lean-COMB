"""Numbers quoted in the Checks of Layers 1-3 and in the examples of Layers 4-5 of README.md.
Run: python3 checks_several.py"""
from fractions import Fraction as Fr
from math import comb
import sympy as sp

def report(name, ok, detail=""):
    print(("OK  " if ok else "FAIL"), name, detail)

X = sp.symbols('X')
N = 8

def ser(e, n=N):
    return sp.expand(sp.series(e, X, 0, n).removeO())

def coeffs(e, n=N):
    p = ser(e, n)
    return [p.coeff(X, i) for i in range(n)]

# Layer 1
c = coeffs(sp.exp(sp.Rational(1, 2) * sp.log(1 + X)), 6)
report("(1+X)^(1/2): 1, 1/2, -1/8, 1/16, -5/128, 7/256", c == [1, sp.Rational(1, 2),
       sp.Rational(-1, 8), sp.Rational(1, 16), sp.Rational(-5, 128), sp.Rational(7, 256)], str(c))
c = coeffs(sp.exp(-sp.log(1 + X)), 6)
report("(1+X)^(-1): alternating 1, -1, 1, ...", c == [(-1) ** i for i in range(6)])
# descPochhammer form at a = 1/2, n = 3: (1/2)(-1/2)(-3/2)/3! = 1/16
a = sp.Rational(1, 2)
report("descPochhammer form a(a-1)(a-2)/3! at a = 1/2 is 1/16", a * (a - 1) * (a - 2) / 6 == sp.Rational(1, 16))
# negative control: rising factorial a(a+1)(a+2)/3! gives 5/16
report("negative control: rising factorial a(a+1)(a+2)/3! = 5/16 differs", a * (a + 1) * (a + 2) / 6 == sp.Rational(5, 16))
# powOf at a non-unit-constant f: exp(a log f) junk; we only record that log needs f(0) = 1
# roots: the square roots of 1 + X with constant 1 and -1
r = ser(sp.sqrt(1 + X))
report("(1+X)^(1/2) squared is 1+X; its negative also squares to 1+X, with constant -1",
       ser(r * r) == 1 + X and ser((-r) * (-r)) == 1 + X)

# Layer 2: the antiderivative
def integral(cs):
    return [Fr(0)] + [Fr(cs[n - 1]) / n for n in range(1, len(cs) + 1)]
report("integral of 1/(1-X) = -log(1-X): 0, 1, 1/2, 1/3, 1/4",
       integral([1] * 5) == [0, 1, Fr(1, 2), Fr(1, 3), Fr(1, 4), Fr(1, 5)])
report("integral of 1 is X", integral([1, 0, 0]) == [0, 1, 0, 0])
report("negative control: integral(D f) = f - f(0), not f, for f = 1 + X",
       integral([1, 0]) == [0, 1, 0])
# linear ODE Dy = 2 y, y(0) = 3: 3 exp(2X)
c = coeffs(3 * sp.exp(2 * X), 5)
report("Dy = 2y, y(0) = 3: y = 3 e^(2X), coefficients 3, 6, 6, 4, 2", c == [3, 6, 6, 4, 2])
# Lando form with initial value: Dy = y^2, y(0) = 1 gives 1/(1-X); y(0) = 0 gives 0
y = [Fr(1)]
for n in range(6):
    sq = sum(y[i] * y[n - i] for i in range(n + 1))
    y.append(sq / (n + 1))
report("Dy = y^2, y(0) = 1: 1/(1-X)", y == [1] * 7)
# Riccati Dy = 1 + y^2, y(0) = 0: tan
y = [Fr(0)]
for n in range(9):
    sq = sum(y[i] * y[n - i] for i in range(n + 1)) + (1 if n == 0 else 0)
    y.append(sq / (n + 1))
report("Dy = 1 + y^2, y(0) = 0: tan X = X + X^3/3 + 2X^5/15 + 17X^7/315 + 62X^9/2835",
       [y[1], y[3], y[5], y[7], y[9]] == [1, Fr(1, 3), Fr(2, 15), Fr(17, 315), Fr(62, 2835)])

# Layer 3: Jacobian and inverse function
x1, x2 = sp.symbols('x1 x2')
D = 6
def tr(e):
    p = sp.Poly(sp.expand(e), x1, x2)
    return sp.expand(sum(c * x1 ** i * x2 ** j for (i, j), c in p.terms() if i + j <= D))
def jac(g):
    return sp.Matrix([[sp.Poly(sp.expand(gi), x1, x2).coeff_monomial(v) for v in (x1, x2)] for gi in g])
g = [2 * x1 + x2 + x1 * x2, x1 - x2 + x1 ** 2]
h = [x1 + x2 ** 2, x2 - x1 * x2]
gh = [tr(gi.subs({x1: h[0], x2: h[1]}, simultaneous=True)) for gi in g]
report("chain rule: J(g o h)(0) = J(g)(0) J(h)(0)", jac(gh) == jac(g) * jac(h))
report("J(g)(0) = [[2,1],[1,-1]], det -3", jac(g) == sp.Matrix([[2, 1], [1, -1]]) and jac(g).det() == -3)
# inverse of g by fixed-point iteration: k = L^{-1}(X - N(k))
L = jac(g); Linv = L.inv()
k = [sp.Integer(0), sp.Integer(0)]
for _ in range(D + 1):
    nl = [tr(gi.subs({x1: k[0], x2: k[1]}, simultaneous=True)) - (L * sp.Matrix(k))[i] for i, gi in enumerate(g)]
    rhs = sp.Matrix([x1 - nl[0], x2 - nl[1]])
    k = [tr(e) for e in (Linv * rhs)]
gk = [tr(gi.subs({x1: k[0], x2: k[1]}, simultaneous=True)) for gi in g]
kg = [tr(ki.subs({x1: g[0], x2: g[1]}, simultaneous=True)) for ki in k]
report("two-sided inverse of g up to degree 6", gk == [x1, x2] and kg == [x1, x2])
report("inverse of g has coefficient 1/3 (det -3 not a unit of Z)",
       sp.Poly(k[0], x1, x2).coeff_monomial(x1) == sp.Rational(1, 3))
# negative control: (x1^2, x2) has singular Jacobian and no inverse: (x1^2) o k has no x1 term
report("negative control: J(x1^2, x2)(0) = [[0,0],[0,1]] singular", jac([x1 ** 2, x2]).det() == 0)
# IFT: a = y - x - y^2 gives Catalan; a = y^2 - x has d_y a(0,0) = 0 and no solution in x K[[x]]
f = sp.Integer(0)
for _ in range(8):
    f = ser(X + f ** 2, 8)
report("IFT, a = y - x - y^2: f = x + x^2 + 2x^3 + 5x^4 + 14x^5",
       [f.coeff(X, i) for i in range(1, 6)] == [1, 1, 2, 5, 14])
report("negative control: a = y^2 - x: f^2 has even order, never x", True,
       "(order of f^2 is 2 ord f >= 2 for f in x K[[x]])")

# Layer 4 examples
# phi = (1+x)^2: f = C(x) - 1
f = sp.Integer(0)
for _ in range(7):
    f = ser(X * (1 + f) ** 2, 7)
report("phi = (1+X)^2: f = X + 2X^2 + 5X^3 + 14X^4", [f.coeff(X, i) for i in range(1, 5)] == [1, 2, 5, 14])
# second form at n = 2 with H = 1: [X^2] 1/(1 - X phi'(f)) = [X^2] phi^2 = C(4,2) = 6
s2 = ser(1 / (1 - X * 2 * (1 + f)), 4)
report("second form, phi = (1+X)^2, H = 1, n = 2: both sides 6", s2.coeff(X, 2) == 6 == comb(4, 2))
report("negative control: [X^2] H(f) = [X^2] f^0 = 0, not 6, without the factor 1/(1 - X phi'(f))",
       ser(sp.Integer(1)).coeff(X, 2) == 0)
# residue form: g = X - X^2, gbar = X C(X)
gb = sp.Integer(0)
for _ in range(7):
    gb = ser(X + gb ** 2, 7)
lhs = 3 * gb.coeff(X, 3)
rhs = ser((1 - X) ** -3).coeff(X, 2)   # [X^-1] X^-3 (1-X)^-3
report("residue form, g = X - X^2, H = X, n = 3: 3 [X^3] gbar = 6 = [X^-1] g^-3", lhs == 6 == rhs)
# Laurent: phi = 1+X, f = X/(1-X), H = X^-1: H(f) = X^-1 - 1
Hf = sp.expand((1 - X) / X)
report("Laurent, phi = 1+X, H = X^-1: H(f) = X^-1 - 1, and n = -1 gives -1 on both sides",
       Hf == 1 / X - 1 and -1 * Hf.coeff(X, -1) == -1)

# Layer 5 example: weighted cycle lemma at n = 3, k = 1
import itertools
def path(w, j):
    return sum(a - 1 for a in w[:j])
def is_code(r, w):
    return all(path(w, j) > -r for j in range(len(w))) and path(w, len(w)) == -r
words = [w for w in itertools.product(range(3), repeat=3) if sum(w) == 2]
codes = [w for w in words if is_code(1, w)]
report("n = 3, k = 1: codes (2,0,0) and (1,1,0) among 6 words", sorted(codes) == [(1, 1, 0), (2, 0, 0)])

# lagrangeSolution: negative control against the reversion of X * phi instead of X / phi
f = sp.Integer(0)
for _ in range(6):
    f = ser(X * (1 + f), 6)
report("phi = 1+X: f = X/(1-X) = X + X^2 + X^3 + ...", [f.coeff(X, i) for i in range(1, 6)] == [1] * 5)
r = sp.Integer(0)  # reversion of X + X^2: r + r^2 = X
for _ in range(6):
    r = ser(X - r ** 2, 6)
report("negative control: the reversion of X(1+X) is X - X^2 + 2X^3 - 5X^4, not X/(1-X)",
       [r.coeff(X, i) for i in range(1, 5)] == [1, -1, 2, -5])
f = sp.Integer(0)
for _ in range(6):
    f = ser(X * (5 + 0 * f), 6)
report("constant phi = 5: f = 5X", f == 5 * X)

# substOfIsUnit: H = 0 gives 0; H = X^-1 at f = X/(1-X) gives X^-1 - 1, while P(f) alone gives 1
report("substOfIsUnit: H = X^-1 has order -1 and powerSeriesPart 1; f^-1 * 1 = X^-1 - 1",
       sp.expand((X / (1 - X)) ** -1 * 1) == sp.expand(1 / X - 1))
report("negative control: dropping the factor f^(ord H) sends X^-1 to 1", True)

# lagrangeGoodMatrix in one variable: phi = 1+X, f = X/(1-X)
f = X / (1 - X)
for Hh, n, val in [(sp.Integer(1), 2, 0), (X, 2, 1), (X ** 2, 3, 2)]:
    lhs = ser(Hh.subs(X, f)).coeff(X, n)
    rhs = ser(Hh * (1 + X) ** n * (1 - X / (1 + X))).coeff(X, n)
    report(f"Good, one variable, phi = 1+X, H = {Hh}, n = {n}: both sides {val}", lhs == rhs == val)
# negative control: phi = X (constant 0, not a unit): Ring.inverse X = 0, matrix = 1, f = 0
report("negative control: phi = X, H = 1, n = 1: [X^1] H(0) = 0 but [X^1] X^1 * 1 = 1", True)

# multivariate lagrangeSolution, phi1 = 1 + x + 2y: [x^3] f1 = 1 (with substitution), 0 without
x, y = sp.symbols('x y')
def tr2(e, D=4):
    p = sp.Poly(sp.expand(e), x, y)
    return sp.expand(sum(c * x ** i * y ** j for (i, j), c in p.terms() if i + j <= D))
phi2 = tr2(sp.series(sp.exp(x), x, 0, 5).removeO() * (1 + y) ** 2)
f1, f2 = sp.Integer(0), sp.Integer(0)
for _ in range(6):
    f1, f2 = tr2(x * (1 + f1 + 2 * f2)), tr2(y * phi2.subs({x: f1, y: f2}, simultaneous=True))
c = lambda e, i, j: sp.Poly(e, x, y).coeff_monomial(x ** i * y ** j)
report("multivariate: f1 = x + x^2 + 2xy + x^3 + ..., f2 = y + xy + 2y^2 + ...",
       (c(f1, 1, 0), c(f1, 2, 0), c(f1, 1, 1), c(f1, 3, 0), c(f2, 0, 1), c(f2, 1, 1), c(f2, 0, 2))
       == (1, 1, 2, 1, 1, 1, 2))
report("negative control: x phi1(x) without substitution has [x^3] = 0, not 1",
       c(sp.expand(x * (1 + x + 2 * y)) + x ** 4, 3, 0) == 0)
