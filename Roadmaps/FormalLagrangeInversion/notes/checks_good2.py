"""Two-variable check of Good's formula (6.2) and of the 6.1 expansions, exact rationals.
Truncated bivariate series as dicts {(i, j): Fraction}, total degree <= D.
Run: python3 -I checks_good2.py"""
from fractions import Fraction as Fr
from math import factorial
import itertools

D = 4

def tr(p):
    return {k: v for k, v in p.items() if k[0] + k[1] <= D and v != 0}

def add(*ps):
    r = {}
    for p in ps:
        for k, v in p.items():
            r[k] = r.get(k, 0) + v
    return tr(r)

def scal(c, p):
    return tr({k: c * v for k, v in p.items()})

def mul(p, q):
    r = {}
    for (a, b), u in p.items():
        for (c, d), v in q.items():
            if a + b + c + d <= D:
                r[(a + c, b + d)] = r.get((a + c, b + d), 0) + u * v
    return tr(r)

def pw(p, n):
    r = {(0, 0): Fr(1)}
    for _ in range(n):
        r = mul(r, p)
    return r

def inv(p):
    # inverse of a series with unit constant term
    c = p[(0, 0)]
    q = add(p, {(0, 0): -c})          # p = c (1 + q/c)
    u = scal(Fr(-1) / c, q)
    r, t = {(0, 0): Fr(1)}, {(0, 0): Fr(1)}
    for _ in range(D):
        t = mul(t, u)
        r = add(r, t)
    return scal(Fr(1) / c, r)

def dx(p):
    return tr({(a - 1, b): a * v for (a, b), v in p.items() if a > 0})

def dy(p):
    return tr({(a, b - 1): b * v for (a, b), v in p.items() if b > 0})

X = {(1, 0): Fr(1)}
Y = {(0, 1): Fr(1)}
ONE = {(0, 0): Fr(1)}

def subst(F, g1, g2):
    """F given as dict; substitute x -> g1, y -> g2 (zero constant terms)."""
    r = {}
    for (a, b), v in F.items():
        r = add(r, scal(v, mul(pw(g1, a), pw(g2, b))))
    return r

def expx():
    return {(k, 0): Fr(1, factorial(k)) for k in range(D + 1)}

def solve(p1, p2):
    f1, f2 = {}, {}
    for _ in range(D + 2):
        f1, f2 = mul(X, subst(p1, f1, f2)), mul(Y, subst(p2, f1, f2))
    return f1, f2

def good_rhs(H, p1, p2, n, det=True):
    i1, i2 = inv(p1), inv(p2)
    m11 = add(ONE, scal(-1, mul(mul(X, i1), dx(p1))))
    m12 = scal(-1, mul(mul(Y, i1), dy(p1)))
    m21 = scal(-1, mul(mul(X, i2), dx(p2)))
    m22 = add(ONE, scal(-1, mul(mul(Y, i2), dy(p2))))
    dt = add(mul(m11, m22), scal(-1, mul(m12, m21))) if det else ONE
    return mul(mul(H, mul(pw(p1, n[0]), pw(p2, n[1]))), dt).get(n, Fr(0))

def check(name, H, p1, p2):
    f1, f2 = solve(p1, p2)
    lhs = subst(H, f1, f2)
    ok, fails_nodet = True, []
    for n in itertools.product(range(D + 1), repeat=2):
        if sum(n) > D:
            continue
        l, r = lhs.get(n, Fr(0)), good_rhs(H, p1, p2, n)
        if l != r:
            ok = False
            print("  mismatch", n, l, r)
        if l != good_rhs(H, p1, p2, n, det=False):
            fails_nodet.append(n)
    print(("OK  " if ok else "FAIL"), name, "Good's formula for all n with n1 + n2 <=", D)
    print("     without the determinant it fails at", fails_nodet)
    return f1, f2, lhs

# Example of the README (6.1, 6.2): phi1 = 1 + x + 2y, phi2 = e^x (1 + y)^2, H = 1 + 3x - y + xy^2
p1 = add(ONE, X, scal(2, Y))
p2 = mul(expx(), pw(add(ONE, Y), 2))
H = add(ONE, scal(3, X), scal(-1, Y), mul(X, mul(Y, Y)))
f1, f2, lhs = check("README example", H, p1, p2)
print("f1 =", sorted(f1.items()))
print("f2 =", sorted(f2.items()))
print("OK  " if (f1.get((1, 0)), f1.get((2, 0)), f1.get((1, 1)), f1.get((3, 0))) == (1, 1, 2, 1)
      else "FAIL", "f1 = x + x^2 + 2xy + x^3 + ...")
print("OK  " if (f2.get((0, 1)), f2.get((1, 1)), f2.get((0, 2))) == (1, 1, 2)
      else "FAIL", "f2 = y + xy + 2y^2 + ...")
print("OK  " if f1.get((0, 1), 0) == 0 and f2.get((1, 0), 0) == 0 else "FAIL",
      "f1 has no y term, f2 no x term")
print("negative control 6.1: [x^3] (x phi1) =", mul(X, p1).get((3, 0), 0), "; [x^3] f1 =",
      f1.get((3, 0)))
print("H(f) at (1,1), (2,1), (1,2):", lhs.get((1, 1)), lhs.get((2, 1)), lhs.get((1, 2)))

# Second example with non-1 unit constants and cross terms
p1b = add(scal(2, ONE), scal(-1, X), mul(X, Y), scal(3, mul(Y, Y)))
p2b = add(scal(Fr(1, 3), ONE), scal(5, X), scal(-2, Y), mul(X, X))
Hb = add(scal(2, ONE), X, scal(4, mul(Y, Y)), scal(-1, mul(X, mul(X, Y))))
check("phi1 = 2 - x + xy + 3y^2, phi2 = 1/3 + 5x - 2y + x^2, H = 2 + x + 4y^2 - x^2y", Hb, p1b, p2b)

# Named negative control of 6.2 (README example)
for n in [(1, 0), (0, 1), (1, 1)]:
    print("README example at n =", n, ": [x^n] H(f) =", lhs.get(n, Fr(0)),
          ", with determinant", good_rhs(H, p1, p2, n), ", without", good_rhs(H, p1, p2, n, det=False))
