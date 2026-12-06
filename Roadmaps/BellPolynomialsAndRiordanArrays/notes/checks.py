"""Numerical checks for the BellPolynomialsAndRiordanArrays roadmap.

Exact arithmetic (fractions and sympy polynomials) on truncated power series of length N.
Run: python3 checks.py > checks.out
"""
from fractions import Fraction as F
from math import comb, factorial
from itertools import product
import random
import sympy as sp

N = 9  # series truncated at t^N (coefficients 0..N-1)


# ---------- truncated power series ----------
def mul(a, b):
    c = [0] * N
    for i in range(N):
        if a[i] == 0:
            continue
        for j in range(N - i):
            c[i + j] += a[i] * b[j]
    return c


def pw(a, k):
    r = [1] + [0] * (N - 1)
    for _ in range(k):
        r = mul(r, a)
    return r


def subst(A, h):  # A(h), h(0) = 0
    assert h[0] == 0
    r = [0] * N
    hk = [1] + [0] * (N - 1)
    for k in range(N):
        r = [x + A[k] * y for x, y in zip(r, hk)]
        hk = mul(hk, h)
    return r


def inv(a):  # multiplicative inverse, a(0) invertible
    b = [0] * N
    b[0] = F(1) / a[0]
    for n in range(1, N):
        b[n] = -sum(a[i] * b[n - i] for i in range(1, n + 1)) / a[0]
    return b


def revert(h):  # compositional inverse, h(0)=0, h1 unit
    g = [F(0), F(1) / h[1]] + [F(0)] * (N - 2)
    for _ in range(N):
        e = subst(h, g)
        e[1] -= 1
        g = [gi - ei / h[1] for gi, ei in zip(g, e)]
    assert subst(h, g)[:N] == [0, 1] + [0] * (N - 2)
    return g


X = [0, 1] + [0] * (N - 2)
ONE = [1] + [0] * (N - 1)
GEO = [1] * N  # 1/(1-t)
EXP = [F(1, factorial(n)) for n in range(N)]
EXPm1 = [0] + EXP[1:]
LOG1p = [0] + [F((-1) ** (n + 1), n) for n in range(1, N)]
MLOG1m = [0] + [F(1, n) for n in range(1, N)]  # -log(1-t)


def riordan(d, h, M=N):
    return [[mul(d, pw(h, k))[n] for k in range(M)] for n in range(M)]


def exp_riordan(g, f, M=N):
    return [[F(factorial(n), factorial(k)) * mul(g, pw(f, k))[n] for k in range(M)]
            for n in range(M)]


def matmul(P, Q):
    M = len(P)
    return [[sum(P[n][j] * Q[j][k] for j in range(M)) for k in range(M)] for n in range(M)]


def show(name, val):
    print(f"{name}: {val}")


def rnd_series(c0=None, nz=False):
    s = [F(random.randint(-3, 3), random.randint(1, 3)) for _ in range(N)]
    if c0 is not None:
        s[0] = F(c0)
    if nz and s[1] == 0:
        s[1] = F(1)
    return s


random.seed(1)
print("== Layer 1: Riordan arrays ==")
P = riordan(GEO, mul(X, GEO))
show("Pascal (1/(1-t), t/(1-t)) rows 0..5", [P[n][:n + 1] for n in range(6)])
show("Pascal entries = choose(n,k) for n,k < 9", all(P[n][k] == comb(n, k)
     for n in range(N) for k in range(N)))
CAT = [F(comb(2 * n, n), n + 1) for n in range(N)]
Ct = riordan(CAT, mul(X, CAT))
show("Catalan (C, tC) rows 0..5", [[int(x) for x in Ct[n][:n + 1]] for n in range(6)])
# negative control: h(0) != 0 gives a non-triangular array
show("neg: (1, 1 + t) entry (0, 3) (not lower triangular)", riordan(ONE, [1, 1] + [0] * (N - 2))[0][3])
# FTRA and product on random series
ok = True
for trial in range(5):
    d = rnd_series(c0=1); h = rnd_series(c0=0); A = rnd_series()
    R = riordan(d, h)
    rhs = mul(d, subst(A, h))
    ok &= all(sum(R[n][k] * A[k] for k in range(n + 1)) == rhs[n] for n in range(N))
show("FTRA sum_k d_{n,k} a_k = [t^n] d A(h), 5 random triples, n < 9", ok)
ok = True
for trial in range(5):
    d = rnd_series(c0=1); h = rnd_series(c0=0, nz=True); e = rnd_series(c0=2); g = rnd_series(c0=0)
    L = matmul(riordan(d, h), riordan(e, g))
    Rr = riordan(mul(d, subst(e, h)), subst(g, h))
    ok &= L == Rr
show("product (d,h)(e,g) = (d e(h), g(h)), 5 random cases", ok)
# negative control: the wrong order g(h) vs h(g)
d, h, e, g = ONE, [0, 1, 1] + [0] * (N - 3), ONE, [0, 1, 0, 1] + [0] * (N - 4)
L = matmul(riordan(d, h), riordan(e, g))
show("neg: (1,t+t^2)(1,t+t^3) entry (4,1): product, (1, g(h)), wrong order (1, h(g))",
     (L[4][1], riordan(ONE, subst(g, h))[4][1], riordan(ONE, subst(h, g))[4][1]))
# degenerate
show("diagonal of (2+t, 3t+t^2): d0*h1^n, n<5", [riordan([2, 1] + [0] * (N - 2), [0, 3, 1] + [0] * (N - 3))[n][n] for n in range(5)])

print("\n== Layer 2: Riordan group ==")
d = [F(2), F(1), F(-1)] + [F(0)] * (N - 3); h = [F(0), F(1), F(1)] + [F(0)] * (N - 3)
hb = revert(h)
dinv = inv(subst(d, hb))
I = matmul(riordan(d, h), riordan(dinv, hb))
show("(d,h)(1/d(hbar), hbar) = identity for d=2+t-t^2, h=t+t^2",
     all(I[n][k] == (1 if n == k else 0) for n in range(N) for k in range(N)))
show("hbar for h = t + t^2 (Catalan, signed)", [int(x) for x in hb])
# negative control: 1/d instead of 1/d(hbar)
I2 = matmul(riordan(d, h), riordan(inv(d), hb))
show("neg: (d,h)(1/d, hbar) entry (2,0) (nonzero)", I2[2][0])
# truncation
d2 = rnd_series(c0=1); h2 = rnd_series(c0=0, nz=True)
A = riordan(d, h); B = riordan(d2, h2)
AB = riordan(mul(d, subst(d2, h)), subst(h2, h))
ok = all(AB[n][k] == sum(A[n][j] * B[j][k] for j in range(4)) for n in range(4) for k in range(4))
show("truncation 4x4 blocks multiply", ok)
# Appell Toeplitz
u = [F(3), F(1), F(4), F(1), F(5)] + [F(0)] * (N - 5)
Ap = riordan(u, X)
show("Appell (3+t+4t^2+t^3+5t^4, t) rows 0..4", [[int(x) for x in Ap[n][:n + 1]] for n in range(5)])
# Bell subgroup product closure
g1 = [F(1), F(2)] + [F(0)] * (N - 2); g2 = [F(1), F(0), F(-1)] + [F(0)] * (N - 3)
pr_d = mul(g1, subst(g2, mul(X, g1))); pr_h = subst(mul(X, g2), mul(X, g1))
show("Bell subgroup: (g1,t g1)(g2,t g2) has h = t d", pr_h == mul(X, pr_d))

print("\n== Layer 3: A- and Z-sequences ==")
def a_seq(h):
    hb = revert(h)
    # A = t / hbar = (h/t)(hbar)
    return subst(h[1:] + [0], hb)

def z_from_matrix(M):
    z = []
    for n in range(N - 1):
        s = M[n + 1][0] - sum(z[j] * M[n][j] for j in range(n))
        z.append(s / M[n][n])
    return z

hP = mul(X, GEO)
show("A-sequence of Pascal (1/(1-t), t/(1-t))", a_seq(hP)[:6])
show("A-sequence of Catalan (C, tC)", [int(x) for x in a_seq(mul(X, CAT))[:6]])
show("Z-sequence of Pascal", [int(x) for x in z_from_matrix(P)[:6]])
show("Z-sequence of Catalan", [int(x) for x in z_from_matrix(Ct)[:6]])
show("neg: h/t for Pascal (not the A-sequence)", hP[1:7])
# recurrence check
def check_A(M, a):
    return all(M[n + 1][k + 1] == sum(a[j] * M[n][k + j] for j in range(N - k)
               if k + j < N) for n in range(N - 1) for k in range(N - 1))
show("Pascal rows satisfy A-recurrence with A = 1 + t", check_A(P, [1, 1] + [0] * (N - 2)))
show("Catalan rows satisfy A-recurrence with A = 1/(1-t)", check_A(Ct, [1] * N))
dR = [F(2), F(1), F(-1)] + [F(0)] * (N - 3)
R = riordan(dR, h)
z = z_from_matrix(R) + [0]
lhs = mul(dR, [a - b for a, b in zip(ONE, mul(X, subst(z, h)))])
show("d (1 - t Z(h)) = d(0) for d = 2+t-t^2, h = t+t^2", lhs == [2] + [0] * (N - 1))
show("identity matrix: A = 1, Z = 0", (a_seq(X)[:3], z_from_matrix(riordan(ONE, X))[:3]))
show("a0 = h1 for h = 3t + t^2", a_seq([F(0), F(3), F(1)] + [F(0)] * (N - 3))[0])

print("\n== Layer 4: partial Bell polynomials ==")
xs = sp.symbols('x0:12')


def set_partitions(s):
    if not s:
        yield []
        return
    first, rest = s[0], s[1:]
    for p in set_partitions(rest):
        yield [[first]] + p
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]


def bell_sp(n, k):  # definition by set partitions
    return sp.expand(sum(sp.prod([xs[len(B)] for B in p]) for p in set_partitions(list(range(n)))
                         if len(p) == k))


def bell_rec(n, k, memo={}):
    if (n, k) in memo:
        return memo[(n, k)]
    if n == 0 and k == 0:
        r = sp.Integer(1)
    elif n == 0 or k == 0:
        r = sp.Integer(0)
    else:
        r = sp.expand(sum(comb(n - 1, i) * xs[i + 1] * bell_rec(n - 1 - i, k - 1) for i in range(n)))
    memo[(n, k)] = r
    return r


B = {(n, k): bell_sp(n, k) for n in range(8) for k in range(8)}
show("Table: B_{n,k} for 1 <= k <= n <= 5", {(n, k): B[(n, k)] for n in range(1, 6) for k in range(1, n + 1)})
show("set-partition definition = recurrence (11.11), n,k < 8",
     all(sp.expand(B[(n, k)] - bell_rec(n, k)) == 0 for n in range(8) for k in range(8)))
show("B_{0,0}, B_{3,0}, B_{2,3}", (B[(0, 0)], B[(3, 0)], B[(2, 3)]))
show("neg: B_{0,1} = 0, not x_0", B[(0, 1)])
# multinomial / Multiset.bell
def mbell(m):
    from collections import Counter
    n = sum(m)
    den = 1
    for j in m:
        den *= factorial(j)
    for j, c in Counter(m).items():
        if j != 0:
            den *= factorial(c)
    return factorial(n) // den

ok = True
from collections import Counter
for n in range(1, 8):
    cnt = Counter(tuple(sorted(len(B_) for B_ in p)) for p in set_partitions(list(range(n))))
    ok &= all(c == mbell(list(m)) for m, c in cnt.items())
show("Multiset.bell m counts partitions of [n] with block sizes m, n <= 7", ok)
show("neg: Multiset.bell {0} (formula) vs partitions of the empty set with sizes {0}", (mbell([0]), 0))
show("Multiset.bell {2,2} = 3, {1,1,2} = 6, {1,3} = 4", (mbell([2, 2]), mbell([1, 1, 2]), mbell([1, 3])))
# homogeneity, weight
ok = True
for (n, k), poly in B.items():
    if poly == 0:
        continue
    for mon in sp.Poly(poly, *xs[1:8]).monoms():
        ok &= sum(mon) == k and sum((i + 1) * e for i, e in enumerate(mon)) == n
show("B_{n,k} homogeneous of degree k and weight n, n < 8", ok)
a_, b_ = sp.symbols('a b')
lhs = B[(5, 2)].subs({xs[i]: a_ * b_ ** i * xs[i] for i in range(1, 8)}, simultaneous=True)
show("scaling B_{5,2}(a b^i x_i) = a^2 b^5 B_{5,2}", sp.expand(lhs - a_ ** 2 * b_ ** 5 * B[(5, 2)]) == 0)
show("neg: a^k b^n with exponents swapped fails at (5,2)",
     sp.expand(lhs - a_ ** 5 * b_ ** 2 * B[(5, 2)]) != 0)
show("Comtet [3n']: B_{6,3}(0, x2, 0, ...)", B[(6, 3)].subs({xs[i]: 0 for i in range(12) if i != 2}))
# vars bound
show("vars of B_{6,2} (expect subset of 1..5)", sorted(str(s) for s in B[(6, 2)].free_symbols))
# complete Bell
Y = [sp.expand(sum(B[(n, k)] for k in range(n + 1))) for n in range(8)]
show("Y_0..Y_4", Y[:5])
ys = sp.symbols('y0:12')
ok = True
for n in range(7):
    lhs = Y[n].subs({xs[i]: xs[i] + ys[i] for i in range(12)}, simultaneous=True)
    rhs = sum(comb(n, k) * Y[k] * Y[n - k].subs({xs[i]: ys[i] for i in range(12)}, simultaneous=True)
              for k in range(n + 1))
    ok &= sp.expand(lhs - rhs) == 0
show("Y_n(x + y) = sum_k C(n,k) Y_k(x) Y_{n-k}(y), n < 7", ok)
ok = all(sp.expand(Y[n + 1] - sum(comb(n, k) * xs[k + 1] * Y[n - k] for k in range(n + 1))) == 0
         for n in range(7))
show("Y_{n+1} = sum_k C(n,k) x_{k+1} Y_{n-k}, n < 7", ok)
show("Y_n(1,1,...) = Bell numbers, n < 8", [Y[n].subs({x: 1 for x in xs}) for n in range(8)])

print("\n== Layer 5: Faa di Bruno, Bell matrix, cumulants, special values ==")
def ev(poly, seq):
    return poly.subs({xs[i]: seq[i] for i in range(min(len(seq), 12))}, simultaneous=True)

def egfc(s):  # m! [t^m] s
    return [factorial(m) * s[m] for m in range(N)]

ok = True
for trial in range(4):
    f = rnd_series(); g = rnd_series(c0=0)
    h = subst(f, g)
    gs, fs, hs = egfc(g), egfc(f), egfc(h)
    for n in range(8):
        ok &= hs[n] == sum(fs[k] * ev(B[(n, k)], gs) for k in range(n + 1))
show("Faa di Bruno h_n = sum f_k B_{n,k}(g), 4 random pairs, n < 8", ok)
show("Faa di Bruno f = exp, g = e^t - 1: h_n (Bell numbers)", egfc(subst(EXP, EXPm1))[:8])
ok = True
for trial in range(3):
    f = rnd_series(); g = rnd_series(c0=0)
    h = subst(f, g)
    gs, fs, hs = egfc(g), egfc(f), egfc(h)
    for n in range(7):
        for k in range(7):
            ok &= ev(B[(n, k)], hs) == sum(ev(B[(n, j)], gs) * ev(B[(j, k)], fs) for j in range(n + 1))
show("Bell matrix B(f o g) = B(g) B(f), 3 random pairs, n,k < 7", ok)
f = [F(0), F(1), F(1)] + [F(0)] * (N - 3); g = [F(0), F(1), F(0), F(1, 2)] + [F(0)] * (N - 4)
h = subst(f, g)
gs, fs, hs = egfc(g), egfc(f), egfc(h)
show("neg: B(f o g) vs wrong order B(f) B(g) at (4,1) for f = t + t^2, g = t + t^3/2",
     (ev(B[(4, 1)], hs), sum(ev(B[(4, j)], fs) * ev(B[(j, 1)], gs) for j in range(5))))
# inverse: B(g) B(gbar) = I for g = e^t - 1
gb = revert(EXPm1)
show("B(e^t - 1) B(log(1+t)) = I, n,k < 7",
     all(sum(ev(B[(n, j)], egfc(EXPm1)) * ev(B[(j, k)], egfc(gb)) for j in range(7)) == (1 if n == k else 0)
         for n in range(7) for k in range(7)))

def cumulants(mu):
    return [0] + [sum((-1) ** (k - 1) * factorial(k - 1) * ev(B[(n, k)], mu) for k in range(1, n + 1))
                  for n in range(1, 8)]

def moments_from(kappa):
    Kegf = [F(kappa[n], factorial(n)) for n in range(N)]
    return egfc(subst(EXP, Kegf))

mu_normal = [1, 0, 1, 0, 3, 0, 15, 0]
show("normal law: moments -> cumulants", cumulants(mu_normal))
show("normal law: exp(t^2/2) moments", moments_from([0, 0, 1] + [0] * (N - 3))[:8])
mu_exp = [factorial(n) for n in range(8)]
show("Exp(1) law: cumulants (k-1)!", cumulants(mu_exp))
mu_poi = [1, 1, 2, 5, 15, 52, 203, 877]
show("Poisson(1): cumulants", cumulants(mu_poi))
show("two-point law P(0)=P(1)=1/2: mu_n = 1/2 (n>=1), cumulants",
     cumulants([1] + [F(1, 2)] * 7))
show("neg: dropping (k-1)! for Exp(1) gives",
     [0] + [sum((-1) ** (k - 1) * ev(B[(n, k)], mu_exp) for k in range(1, n + 1)) for n in range(1, 6)])
show("neg: mu_0 = 2 (exp K has constant term 1), formula still returns",
     cumulants([2, 0, 1, 0, 3, 0, 15, 0])[:5])
# Moebius form: (-1)^{k-1}(k-1)! = mu(pi, top) in partition lattice: n=3,4,5 values mu(bot,top)
show("(-1)^{k-1}(k-1)! for k = 3,4,5", [(-1) ** (k - 1) * factorial(k - 1) for k in (3, 4, 5)])
# special values
def S2(n, k):
    return sum((-1) ** (k - j) * comb(k, j) * j ** n for j in range(k + 1)) // factorial(k)

def c1(n, k):  # unsigned Stirling first kind
    if n == 0 and k == 0:
        return 1
    if n == 0 or k == 0:
        return 0
    return (n - 1) * c1(n - 1, k) + c1(n - 1, k - 1)

def lah(n, k):
    if n == 0 and k == 0:
        return 1
    if n == 0 or k == 0:
        return 0
    return (n + k - 1) * lah(n - 1, k) + lah(n - 1, k - 1)

ones = [0] + [1] * 11
fact0 = [0] + [factorial(m - 1) for m in range(1, 12)]
fact1 = [0] + [factorial(m) for m in range(1, 12)]
nat = list(range(12))
tree = [0] + [m ** (m - 1) for m in range(1, 12)]
show("B_{n,k}(1,1,...) = S(n,k), n,k < 8", all(ev(B[(n, k)], ones) == S2(n, k) for n in range(8) for k in range(8)))
show("B_{n,k}(0!,1!,...) = c(n,k), n,k < 8", all(ev(B[(n, k)], fact0) == c1(n, k) for n in range(8) for k in range(8)))
show("B_{n,k}(1!,2!,...) = L(n,k), n,k < 8", all(ev(B[(n, k)], fact1) == lah(n, k) for n in range(8) for k in range(8)))
show("B_{n,k}(1,2,3,...) = C(n,k) k^(n-k), n,k < 8",
     all(ev(B[(n, k)], nat) == (comb(n, k) * k ** (n - k) if k <= n else 0)
         for n in range(8) for k in range(8)))
show("B_{n,k}(1,2,9,64,...) = C(n,k) k n^(n-k-1), 1 <= k <= n < 8",
     all(ev(B[(n, k)], tree) == comb(n, k) * k * F(n) ** (n - k - 1) for n in range(1, 8) for k in range(1, n + 1)))
show("sample: S(5,2), c(5,2), L(4,2), idempotent(4,2), forests(4,2)",
     (ev(B[(5, 2)], ones), ev(B[(5, 2)], fact0), ev(B[(4, 2)], fact1), ev(B[(4, 2)], nat), ev(B[(4, 2)], tree)))
show("neg: B_{4,2}(1!,2!,...) = 36, while C(n-1,k-1) n!/k! with n!/k! dropped gives", comb(3, 1))
show("neg: B_{0,0}(1,2,...) = 1 = C(0,0) 0^0, Python 0**0", 0 ** 0)

print("\n== Layer 6: exponential Riordan arrays ==")
PE = exp_riordan(EXP, X)
show("[e^t, t] = Pascal, n,k < 9", all(PE[n][k] == comb(n, k) for n in range(N) for k in range(N)))
S2a = exp_riordan(ONE, EXPm1)
show("[1, e^t - 1] = S(n,k), n,k < 9", all(S2a[n][k] == S2(n, k) for n in range(N) for k in range(N)))
c1a = exp_riordan(ONE, MLOG1m)
show("[1, -log(1-t)] = c(n,k), n,k < 9", all(c1a[n][k] == c1(n, k) for n in range(N) for k in range(N)))
s1a = exp_riordan(ONE, LOG1p)
show("[1, log(1+t)] = s(n,k) = (-1)^(n-k) c(n,k)",
     all(s1a[n][k] == (-1) ** (n - k) * c1(n, k) for n in range(N) for k in range(N)))
La = exp_riordan(ONE, mul(X, GEO))
show("[1, t/(1-t)] = L(n,k), n,k < 9", all(La[n][k] == lah(n, k) for n in range(N) for k in range(N)))
show("rows 0..4 of [1, t/(1-t)]", [[int(x) for x in La[n][:n + 1]] for n in range(5)])
show("[1,e^t-1][1,log(1+t)] = I (Stirling orthogonality)",
     matmul(S2a, s1a) == [[1 if n == k else 0 for k in range(N)] for n in range(N)])
show("[1,t/(1-t)]^2 = [1, t/(1-2t)]: entry (3,1)",
     (matmul(La, La)[3][1], exp_riordan(ONE, subst(mul(X, GEO), mul(X, GEO)))[3][1]))
show("neg: ordinary (1, e^t - 1) entry (3,2) = 2! S(3,2)/3! = 1, not S(3,2) = 3",
     riordan(ONE, EXPm1)[3][2])
ok = True
for trial in range(4):
    g = rnd_series(c0=1); f = rnd_series(c0=0, nz=True); e = rnd_series(c0=1); l = rnd_series(c0=0)
    ok &= matmul(exp_riordan(g, f), exp_riordan(e, l)) == exp_riordan(mul(g, subst(e, f)), subst(l, f))
show("[g,f][e,l] = [g e(f), l(f)], 4 random cases", ok)
ok = True
for trial in range(4):
    g = rnd_series(c0=1); f = rnd_series(c0=0, nz=True)
    E = exp_riordan(g, f); R = riordan(g, f)
    ok &= all(factorial(k) * E[n][k] == factorial(n) * R[n][k] for n in range(N) for k in range(N))
show("k! [g,f]_{n,k} = n! (g,f)_{n,k}, 4 random cases", ok)
a = [random.randint(-3, 3) for _ in range(N)]
g = rnd_series(c0=1); f = rnd_series(c0=0, nz=True)
E = exp_riordan(g, f)
rhs = mul(g, subst([F(a[k], factorial(k)) for k in range(N)], f))
show("FTRA exponential: sum_k [g,f]_{n,k} a_k = n! [t^n] g A(f)",
     all(sum(E[n][k] * a[k] for k in range(n + 1)) == factorial(n) * rhs[n] for n in range(N)))
show("Bell matrix [1,g]_{n,k} = B_{n,k}(g) for g = t + 2t^2/2 + ... random",
     all(exp_riordan(ONE, g0)[n][k] == ev(B[(n, k)], egfc(g0)) for g0 in [rnd_series(c0=0)]
         for n in range(7) for k in range(7)))
y = sp.symbols('y')
rowS = [sp.expand(sum(S2a[n][k] * y ** k for k in range(n + 1))) for n in range(5)]
show("row polynomials of [1, e^t - 1] (Touchard)", rowS)
# exponential A-sequence (6.2.5) with c_n = 1/n!: d_{n+1,k+1} = sum_j (k+1)! n! / ((n+1)! ... )
A_S = a_seq(EXPm1)
show("A-sequence of [1, e^t - 1] (t/log(1+t))", A_S[:5])
# (6.2.16): d_{n+1,k+1} = (n+1)/(k+1) sum_j C(k+j, j) j! a_j d_{n,k+j} = sum_j (n+1)(k+j)!/(k+1)! a_j d_{n,k+j}
ok = all(S2a[n + 1][k + 1] == sum(F((n + 1) * factorial(k + j), factorial(k + 1))
                                    * A_S[j] * S2a[n][k + j] for j in range(N - k))
         for n in range(N - 1) for k in range(N - 1))
show("exponential A-recurrence (6.2.16) for [1, e^t - 1]", ok)
bad = all(S2a[n + 1][k + 1] == sum(A_S[j] * S2a[n][k + j] for j in range(N - k))
          for n in range(N - 1) for k in range(N - 1))
show("neg: ordinary A-recurrence (no factorial weights) for [1, e^t - 1]", bad)

print("\n== Lagrange arrays through Lagrange inversion ==")
for name, Aser in [("A = 1/(1-t) (Catalan)", [F(1)] * N), ("A = 1 + t (Pascal)", [F(1), F(1)] + [F(0)] * (N - 2)),
                   ("A = 2 + t - t^3", [F(2), F(1), F(0), F(-1)] + [F(0)] * (N - 4))]:
    hb = revert(mul(X, inv(Aser)))  # h = lagrangeSolution(A) = reversion of t/A
    M = riordan(ONE, hb)
    ok = all(n * M[n][k] == k * pw(Aser, n)[n - k] for n in range(1, N) for k in range(1, n + 1))
    show(f"n [t^n] h^k = k [t^(n-k)] A^n for h = t A(h), {name}", ok)

print("\n== Over Z and Z/4, and f(0) != 0 (pre-review round 1) ==")
random.seed(7)
ok = True
for trial in range(4):
    g = [0] + [random.randint(-3, 3) for _ in range(N - 1)]  # integer coefficients
    gs = egfc(g)
    for n in range(7):
        gk = [1] + [0] * (N - 1)
        for k in range(7):
            lhs = factorial(n) * gk[n]
            rhs = factorial(k) * ev(B[(n, k)], gs)
            ok &= lhs == rhs and (lhs - rhs) % 4 == 0
            gk = mul(gk, g)
show("n! [t^n] g^k = k! B_{n,k}(g) for integer g (hence over every ring), n,k < 7", ok)
ok = True
for trial in range(3):
    f = [random.randint(-3, 3) for _ in range(N)]; f[0] = 5
    g = [0] + [random.randint(-3, 3) for _ in range(N - 1)]
    h = subst(f, g)
    gs, fs, hs = egfc(g), egfc(f), egfc(h)
    for n in range(7):
        ok &= hs[n] == sum(fs[k] * ev(B[(n, k)], gs) for k in range(n + 1))
        for k in range(7):
            ok &= ev(B[(n, k)], hs) == sum(ev(B[(n, j)], gs) * ev(B[(j, k)], fs) for j in range(n + 1))
show("5.1 and 5.2 over Z with f(0) = 5, n,k < 7", ok)
f = [1, 1] + [0] * (N - 2)
show("neg (route without f - f(0)): 1! [t^1] f^2 / 2! for f = 1 + t, vs B_{1,2}(f) = 0",
     (F(factorial(1) * pw(f, 2)[1], factorial(2)), ev(B[(1, 2)], egfc(f))))
show("Z-sequence needs only a unit diagonal: non-triangular M with unit diagonal, z unique",
     z_from_matrix([[1 if n == k else (2 if k == n + 1 else 0) for k in range(N)] for n in range(N)])[:4])
