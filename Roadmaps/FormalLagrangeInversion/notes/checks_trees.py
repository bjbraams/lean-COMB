"""Checks of Good's formula, Fuss-Catalan powers, the tree function and rooted forests
(README Layers 6-7). Run: python3 checks_trees.py"""
import itertools
from fractions import Fraction as Fr
from math import comb, factorial
import sympy as sp

def report(name, ok, detail=""):
    print(("OK  " if ok else "FAIL"), name, detail)

x, y = sp.symbols('x y')
D = 7  # total degree bound

def trunc2(e):
    p = sp.Poly(sp.expand(e), x, y)
    return sp.expand(sum(c * x ** i * y ** j for (i, j), c in p.terms() if i + j <= D))

def coeff2(e, i, j):
    return sp.Poly(sp.expand(e), x, y).coeff_monomial(x ** i * y ** j)

# Truncated bivariate series as dicts {(i, j): Fraction}, total degree <= D
def tmul(p, q):
    r = {}
    for (a, b), c in p.items():
        for (e, f), d in q.items():
            if a + b + e + f <= D:
                r[(a + e, b + f)] = r.get((a + e, b + f), 0) + c * d
    return {k: v for k, v in r.items() if v != 0}

def tadd(*ps):
    r = {}
    for p in ps:
        for k, v in p.items():
            r[k] = r.get(k, 0) + v
    return {k: v for k, v in r.items() if v != 0}

def tscale(c, p):
    return {k: c * v for k, v in p.items() if c * v != 0}

ONE = {(0, 0): Fr(1)}
XX = {(1, 0): Fr(1)}
YY = {(0, 1): Fr(1)}

def tpow(p, n):
    r = ONE
    for _ in range(n):
        r = tmul(r, p)
    return r

def tinv(p):
    c = p[(0, 0)]
    q = tadd(ONE, tscale(Fr(-1) / c, p))
    acc, term = ONE, ONE
    for _ in range(D):
        term = tmul(term, q)
        acc = tadd(acc, term)
    return tscale(Fr(1) / c, acc)

def tsubst(p, a, b):
    """p(a, b) for a, b with zero constant terms."""
    r = {}
    for (i, j), c in p.items():
        r = tadd(r, tscale(c, tmul(tpow(a, i), tpow(b, j))))
    return r

def tdx(p):
    return {(i - 1, j): c * i for (i, j), c in p.items() if i > 0}

def tdy(p):
    return {(i, j - 1): c * j for (i, j), c in p.items() if j > 0}

# Good: phi1 = 1 + x + 2y, phi2 = exp(x) (1 + y)^2 ; f_i = x_i phi_i(f)
phi1 = {(0, 0): Fr(1), (1, 0): Fr(1), (0, 1): Fr(2)}
ex = {(i, 0): Fr(1, factorial(i)) for i in range(D + 1)}
phi2 = tmul(ex, tpow(tadd(ONE, YY), 2))
f1, f2 = {}, {}
for _ in range(D + 2):
    f1, f2 = tmul(XX, tsubst(phi1, f1, f2)), tmul(YY, tsubst(phi2, f1, f2))
H = {(0, 0): Fr(1), (1, 0): Fr(3), (0, 1): Fr(-1), (1, 2): Fr(1)}
Hf = tsubst(H, f1, f2)
i1, i2 = tinv(phi1), tinv(phi2)
m11 = tadd(ONE, tscale(-1, tmul(XX, tmul(i1, tdx(phi1)))))
m12 = tscale(-1, tmul(YY, tmul(i1, tdy(phi1))))
m21 = tscale(-1, tmul(XX, tmul(i2, tdx(phi2))))
m22 = tadd(ONE, tscale(-1, tmul(YY, tmul(i2, tdy(phi2)))))
detM = tadd(tmul(m11, m22), tscale(-1, tmul(m12, m21)))
ok = True
for n1 in range(0, 4):
    for n2 in range(0, 4):
        rhs = tmul(tmul(H, tmul(tpow(phi1, n1), tpow(phi2, n2))), detM)
        ok = ok and Hf.get((n1, n2), 0) == rhs.get((n1, n2), 0)
report("Good's formula, phi1 = 1+x+2y, phi2 = e^x (1+y)^2, H = 1+3x-y+xy^2, n1, n2 <= 3", ok)
ok2 = all(Hf.get((n1, n2), 0) == tmul(H, tmul(tpow(phi1, n1), tpow(phi2, n2))).get((n1, n2), 0)
          for n1 in range(3) for n2 in range(3))
report("negative control: without the determinant the identity fails", not ok2)

# Fuss-Catalan powers: [x^n] C_s^r = r/n C(sn + r - 1, n - 1) (generalized binomial)
X = sp.symbols('X')
def gbinom(a, k):
    return sp.prod([a - i for i in range(k)]) / sp.factorial(k) if k >= 0 else 0
N = 9
for s in [0, 1, 2, 3]:
    Cs = sum(sp.Rational(comb(s * n + 1, n), s * n + 1) * X ** n for n in range(N))
    # check functional equation
    fe = sp.expand(1 + X * Cs ** s - Cs)
    okfe = all(fe.coeff(X, n) == 0 for n in range(N))
    report(f"C_{s} = 1 + x C_{s}^{s} up to x^{N-1}", okfe)
    for r in [sp.Rational(1, 2), sp.Integer(-1), sp.Integer(3), sp.Rational(-5, 3), sp.Integer(-2 * s) if s else sp.Integer(0)]:
        Cr = sp.series(Cs ** r, X, 0, N).removeO()
        ok = sp.expand(Cr).coeff(X, 0) == 1
        for n in range(1, N):
            ok = ok and sp.simplify(sp.expand(Cr).coeff(X, n) - r / n * gbinom(s * n + r - 1, n - 1)) == 0
        report(f"  [x^n] C_{s}^r = r/n C(sn+r-1, n-1), r = {r}, n = 1..{N-1}", ok)
# the r/(sn+r) C(sn+r, n) form, and the excluded case sn + r = 0
s, r = 2, sp.Integer(-2)
n = 1
val = r / n * gbinom(s * n + r - 1, n - 1)
report("sn + r = 0 (s=2, r=-2, n=1): coefficient -2, while r/(sn+r) is a division by 0",
       val == -2)
ok = all(sp.simplify(r / n * gbinom(s * n + r - 1, n - 1) - r / (s * n + r) * gbinom(s * n + r, n)) == 0
         for s in [1, 2, 3] for r in [sp.Rational(1, 2), sp.Integer(3), sp.Rational(-1, 3)]
         for n in range(1, 7))
report("r/n C(sn+r-1,n-1) = r/(sn+r) C(sn+r,n) when sn+r != 0", ok)

# Tree function
N = 10
T = sum(sp.Rational(n ** (n - 1), factorial(n)) * X ** n for n in range(1, N))
eT = sp.series(sp.exp(T), X, 0, N).removeO()
fe = sp.expand(X * eT - T)
report("T = x e^T up to x^9", all(fe.coeff(X, n) == 0 for n in range(N)))
report("T coefficients n^(n-1)/n!: 1, 1, 3/2, 8/3, 125/24",
       [T.coeff(X, n) for n in range(1, 6)] == [1, 1, sp.Rational(3, 2), sp.Rational(8, 3), sp.Rational(125, 24)])
ok = True
for k in range(1, 6):
    Tk = sp.expand(sp.series(T ** k, X, 0, N).removeO())
    for n in range(k, N):
        ok = ok and Tk.coeff(X, n) == sp.Rational(k * n ** (n - k - 1), factorial(n - k)) if n > k else ok and Tk.coeff(X, n) == 1
report("[x^n] T^k = k n^(n-k-1)/(n-k)! for 1 <= k <= n <= 9 (n = k: 1)", ok)
ok = True
for k in range(1, 6):
    Tk = sp.expand(sp.series(T ** k, X, 0, N).removeO())
    for n in range(k, N):
        ok = ok and factorial(n) * Tk.coeff(X, n) / factorial(k) == comb(n - 1, k - 1) * n ** (n - k)
report("n!/k! [x^n] T^k = C(n-1,k-1) n^(n-k) (k-forest count)", ok)
a = sp.symbols('a')
eaT = sp.expand(sp.series(sp.exp(a * T), X, 0, 8).removeO())
ok = all(sp.simplify(eaT.coeff(X, n) - a * (a + n) ** (n - 1) / factorial(n)) == 0 for n in range(1, 8))
report("[x^n] e^(aT) = a (a+n)^(n-1)/n!, n = 1..7 (GKP (5.60), t = 1)", ok)

# Rooted forests on K_n: edge sets F, acyclic, every vertex joined to exactly one root in R
def components(n, F):
    parent = list(range(n))
    def find(u):
        while parent[u] != u:
            parent[u] = parent[parent[u]]
            u = parent[u]
        return u
    acyclic = True
    for (u, v) in F:
        ru, rv = find(u), find(v)
        if ru == rv:
            acyclic = False
        parent[ru] = rv
    return acyclic, [find(u) for u in range(n)]

def rooted_forests(n, R):
    E = list(itertools.combinations(range(n), 2))
    cnt = 0
    for m in range(0, n):
        for F in itertools.combinations(E, m):
            ac, comp = components(n, F)
            if not ac:
                continue
            if all(sum(1 for r in R if comp[r] == comp[v]) == 1 for v in range(n)):
                cnt += 1
    return cnt

ok = True
table = []
for n in range(0, 6):
    for k in range(0, n + 1):
        R = list(range(k))
        c = rooted_forests(n, R)
        table.append((n, k, c))
        ok = ok and n * c == k * n ** (n - k)
report("n * #rootedForests(K_n, {0..k-1}) = k n^(n-k), 0 <= k <= n <= 5", ok, str(table))
ok = True
for n in range(1, 6):
    for k in range(1, n + 1):
        tot = sum(rooted_forests(n, list(R)) for R in itertools.combinations(range(n), k))
        ok = ok and tot == comb(n - 1, k - 1) * n ** (n - k)
report("k-forests on [n]: C(n-1,k-1) n^(n-k), 1 <= k <= n <= 5", ok)
report("rooted trees n^(n-1): n = 1..5", [n * rooted_forests(n, [0]) for n in range(1, 6)] == [n ** (n - 1) for n in range(1, 6)])
report("negative control: k n^(n-k-1) in natural subtraction at k = n = 3 gives 3, count is 1",
       3 * 3 ** max(3 - 3 - 1, 0) == 3 and rooted_forests(3, [0, 1, 2]) == 1)
