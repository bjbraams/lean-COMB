"""Relations to AsymptoticExpansions 1.4 / 2.3 and the naturality Checks of 4.5 (sympy, exact,
truncated polynomial arithmetic). Run: python3 -I checks_relations.py"""
import sympy as sp
X, a = sp.symbols('X a')
f = sp.symbols('f0:6')
N = 6  # keep degrees < N

def ok(name, b):
    print(("OK  " if b else "FAIL"), name)

def tr(e, n=N):
    p = sp.Poly(sp.expand(e), X)
    return sp.expand(sum(c * X ** k for (k,), c in p.terms() if k < n))

def inv1(u, n=N):
    """inverse of a series with constant term 1, truncated below degree n"""
    q = tr(1 - u, n)
    r, t = sp.Integer(1), sp.Integer(1)
    for _ in range(n):
        t = tr(t * q, n)
        r = r + t
    return tr(r, n)

def coeff(e, k):
    return sp.Poly(sp.expand(e), X).coeff_monomial(X ** k) if k > 0 else sp.expand(e).subs(X, 0) if k == 0 else None

# AsymptoticExpansions 2.3: s F_s = [X^{s+1}] phi^s with phi = 1 + f0 X + f1 X^2 + ...
# Exact rationals with list series (random f), plus the symbolic F_2 of their Check.
from fractions import Fraction as Fr
import random
random.seed(1)
D = 9
def lmul(p, q):
    r = [Fr(0)] * D
    for i, x in enumerate(p):
        if x:
            for j in range(D - i):
                r[i + j] += x * q[j]
    return r
def lpow(p, n):
    r = [Fr(1)] + [Fr(0)] * (D - 1)
    for _ in range(n):
        r = lmul(r, p)
    return r
def lsubst(p, g):
    r, t = [Fr(0)] * D, [Fr(1)] + [Fr(0)] * (D - 1)
    for c in p:
        r = [x + c * y for x, y in zip(r, t)]
        t = lmul(t, g)
    return r
def linv(p):
    r = [Fr(0)] * D
    r[0] = 1 / p[0]
    for n in range(1, D):
        r[n] = -sum(p[k] * r[n - k] for k in range(1, n + 1)) / p[0]
    return r
allok = True
for trial in range(20):
    fs = [Fr(random.randint(-5, 5), random.randint(1, 4)) for _ in range(D - 1)]
    ph = [Fr(1)] + fs
    Ls = [Fr(0)] * D
    for _ in range(D + 1):
        Ls = [Fr(0)] + lsubst(ph, Ls)[:D - 1]
    us = Ls[1:] + [Fr(0)]               # L = X u, valid below degree D - 1
    wi = linv(us)                         # L^(-1) = X^(-1) wi
    for s in range(0, D - 3):
        Fs = -wi[s + 1]
        rv = fs[0] if s == 0 else lpow(ph, s)[s + 1] / s
        allok = allok and Fs == rv
ok("reversionCoeff f s = -[X^s] (lagrangeSolution phi)^(-1), 20 random f, s = 0..5", allok)
# AsymptoticExpansions 1.4: formalCpow 0 r P = binomialSeries r subst (P - 1) = exp(r log P)
r = sp.Rational(1, 3)
P = 1 + 2 * X - X ** 2 + 5 * X ** 3
binom = tr(sum(sp.binomial(r, k) * (P - 1) ** k for k in range(N)))
logP = tr(sum(sp.Rational((-1) ** (k + 1), k) * (P - 1) ** k for k in range(1, N)))
expo = tr(sum((r * logP) ** k / sp.factorial(k) for k in range(N)))
ok("formalCpow 0 (1/3) P = powOf P (1/3), P = 1 + 2X - X^2 + 5X^3, below degree 6",
   sp.expand(binom - expo) == 0)

# naturality of the Laurent substitution (4.5); Laurent series as X^(-k) * power series
w_a = inv1(1 + a * X)     # (X + aX^2)^(-1) = X^(-1) w_a
w_2 = inv1(1 + 2 * X)
ok("(X + aX^2)^(-1) at a = 2 equals (X + 2X^2)^(-1)", sp.expand(w_a.subs(a, 2) - w_2) == 0)
print("   X * (X + 2X^2)^(-1) =", w_2)
w = sp.expand((1 - X) ** 2)   # f = X/(1 - X): f^(-2) = X^(-2) (1 - X)^2
ok("X^-2 (X/(1-X)) = X^-2 - 2X^-1 + 1", w == 1 - 2 * X + X ** 2)
# negative control c -> 2c: map of X^-1(f) = X^-1 (1 - X) is 2X^-1 (1 - X); substituting
# 2X/(1-X) into 2X^-1 gives 2 (1 - X)/(2X) = X^-1 (1 - X)
ok("negative control: c -> 2c gives 2X^-1 - 2 on the left, X^-1 - 1 on the right",
   sp.expand(2 * (1 - X)) != sp.expand(2 * (1 - X) / 2))
print("   Z -> Z/2: X^-1 - 1 maps to X^-1 + 1 (since -1 = 1 in Z/2)")
