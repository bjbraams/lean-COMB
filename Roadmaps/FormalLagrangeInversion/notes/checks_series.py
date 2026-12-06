"""Numerical checks for the FormalLagrangeInversion roadmap (Layers 1-4, 7).

Truncated power series are lists of exact rationals (or sympy expressions).
Run: python3 checks_series.py
"""
from fractions import Fraction as Fr
from math import comb, factorial
import sympy as sp

N = 10  # truncation order: coefficients 0..N-1

def mul(a, b, n=N):
    c = [0] * n
    for i in range(min(n, len(a))):
        if a[i] == 0:
            continue
        for j in range(min(n - i, len(b))):
            c[i + j] += a[i] * b[j]
    return c

def pw(a, k, n=N):
    r = [1] + [0] * (n - 1)
    for _ in range(k):
        r = mul(r, a, n)
    return r

def subst(f, g, n=N):
    """f(g) for g with zero constant term."""
    assert g[0] == 0
    r = [0] * n
    gp = [1] + [0] * (n - 1)
    for k in range(n):
        if k < len(f):
            for i in range(n):
                r[i] += f[k] * gp[i]
        gp = mul(gp, g, n)
    return r

def inv(a, n=N):
    """1/a for a[0] invertible."""
    b = [0] * n
    b[0] = 1 / sp.nsimplify(a[0]) if not isinstance(a[0], Fr) else 1 / a[0]
    for m in range(1, n):
        s = sum(a[i] * b[m - i] for i in range(1, min(m, len(a) - 1) + 1))
        b[m] = -s * b[0]
    return b

def deriv(a):
    return [i * a[i] for i in range(1, len(a))] + [0]

def expS(n=N):
    return [Fr(1, factorial(k)) for k in range(n)]

def logS(n=N):  # log(1+x)
    return [Fr(0)] + [Fr((-1) ** (k + 1), k) for k in range(1, n)]

def sc(c, a):
    return [c * x for x in a]

def add(a, b):
    return [x + y for x, y in zip(a, b)]

def sub(a, b):
    return [x - y for x, y in zip(a, b)]

def logOf(f):
    g = sub(f, [1] + [0] * (N - 1))
    return subst(logS(), g)

def powOf(f, a):
    return subst(expS(), sc(a, logOf(f)))

def gchoose(a, n):
    r = Fr(1)
    for i in range(n):
        r = r * (a - i) / (i + 1)
    return r

out = []
def check(name, ok, detail=""):
    out.append(f"{'OK ' if ok else 'FAIL'} {name} {detail}")
    print(out[-1])

onePX = [Fr(1), Fr(1)] + [Fr(0)] * (N - 2)
# 1.7 binomial series
for a in [Fr(1, 2), Fr(-1), Fr(3, 2), Fr(-2, 3), Fr(0)]:
    p = powOf(onePX, a)
    check(f"(1+x)^{a} = sum C(a,n) x^n", p == [gchoose(a, n) for n in range(N)])
a, b = Fr(1, 2), Fr(-3, 5)
check("powOf_add on (1+x)", powOf(onePX, a + b) == mul(powOf(onePX, a), powOf(onePX, b)))
f = [Fr(1), Fr(2), Fr(-1), Fr(3)] + [Fr(0)] * (N - 4)
check("powOf_powOf on 1+2x-x^2+3x^3", powOf(powOf(f, a), b) == powOf(f, a * b))
check("powOf_natCast 3", powOf(f, Fr(3)) == pw(f, 3))
check("powOf (-1) is inverse", mul(powOf(f, Fr(-1)), f) == [1] + [0] * (N - 1))
g = [Fr(1), Fr(-1), Fr(5)] + [Fr(0)] * (N - 3)
check("mul_powOf", powOf(mul(f, g), a) == mul(powOf(f, a), powOf(g, a)))
# derivative rule f * D(f^a) = a f^a Df (truncate last coeff)
lhs = mul(f, deriv(powOf(f, a)))[: N - 1]
rhs = sc(a, mul(powOf(f, a), deriv(f)))[: N - 1]
check("derivative_powOf", lhs == rhs)
# subst rule (f^a)(h) = (f(h))^a
h = [Fr(0), Fr(1), Fr(1)] + [Fr(0)] * (N - 3)
check("subst_powOf", subst(powOf(f, a), h) == powOf(subst(f, h), a))
# roots: unique root with constant term 1, and -sqrt also squares to f
r2 = powOf(f, Fr(1, 2))
check("root: (f^(1/2))^2 = f", pw(r2, 2) == f)
check("negative control root: (-f^(1/2))^2 = f, constant term -1", pw(sc(-1, r2), 2) == f)
# exp(f+g) = exp f exp g
u = [Fr(0), Fr(1), Fr(2)] + [Fr(0)] * (N - 3)
v = [Fr(0), Fr(-3), Fr(0), Fr(1)] + [Fr(0)] * (N - 4)
check("subst_exp_add", subst(expS(), add(u, v)) == mul(subst(expS(), u), subst(expS(), v)))
# negative control: exp(c + x) is not exp(c) exp(x) as substitution: constant term must vanish
# (no check needed: subst undefined)

# 1.8 linear ODE: Dy = a y, a = 1/(1-x), y(0) = c -> y = c/(1-x)
a1 = [Fr(1)] * N
def integral(a):
    return [Fr(0)] + [a[i] / (i + 1) for i in range(N - 1)]
c = Fr(5, 2)
y = sc(c, subst(expS(), integral(a1)))
check("Dy = y/(1-x): c exp(int a) = c/(1-x)", y == [c] * N)
check("  and solves Dy = a y", deriv(y)[: N - 1] == mul(a1, y)[: N - 1])
# nonlinear Riccati Dy = 1 + y^2, y(0) = 0 -> tan
yy = [Fr(0)] * N
for n in range(N - 1):
    rhs = add([Fr(1)] + [Fr(0)] * (N - 1), mul(yy, yy))
    yy[n + 1] = rhs[n] / (n + 1)
tanc = [Fr(0), Fr(1), Fr(0), Fr(1, 3), Fr(0), Fr(2, 15), Fr(0), Fr(17, 315), Fr(0), Fr(62, 2835)]
check("Riccati Dy = 1 + y^2, y(0)=0 gives tan", yy == tanc)
# Lando: Dy = y^2, y(0) = 1 -> 1/(1-x)
yy = [Fr(1)] + [Fr(0)] * (N - 1)
for n in range(N - 1):
    yy[n + 1] = mul(yy, yy)[n] / (n + 1)
check("Dy = y^2, y(0)=1 gives 1/(1-x)", yy == [Fr(1)] * N)

# 1.10 IFT: a = y - x - y^2 -> f = x + f^2, coefficients Catalan(n-1)
ff = [Fr(0)] * N
for _ in range(N):
    ff = add([Fr(0), Fr(1)] + [Fr(0)] * (N - 2), mul(ff, ff))
cat = lambda n: comb(2 * n, n) // (n + 1)
check("IFT y - x - y^2: [x^n] f = catalan(n-1)", ff == [0] + [cat(n - 1) for n in range(1, N)])

# 3.1 Lagrange inversion over Q and over Z with non-unit phi(0)
def lagrange_solution(phi):
    f = [Fr(0)] * N
    for _ in range(N + 1):
        f = [Fr(0)] + subst(phi, f)[: N - 1]
    return f

def check_lagrange(phi, H, name):
    f = lagrange_solution(phi)
    Hf = subst(H, f)
    ok = True
    for n in range(1, N):
        l = n * Hf[n]
        r = mul(deriv(H), pw(phi, n))[n - 1]
        ok = ok and (l == r)
    check(f"3.1 first form, {name}", ok)
    # second form: [x^n] H(f)/(1 - x phi'(f)) = [x^n] H phi^n
    den = sub([1] + [0] * (N - 1), [0] + subst(deriv(phi), f)[: N - 1])
    lhs = mul(Hf, inv(den))
    ok2 = all(lhs[n] == mul(H, pw(phi, n))[n] for n in range(N))
    check(f"3.2 second form, {name}", ok2)
    return f

H = [Fr(3), Fr(-1), Fr(2), Fr(0), Fr(7)] + [Fr(0)] * (N - 5)
f = check_lagrange([Fr(1), Fr(2), Fr(1)] + [Fr(0)] * (N - 3), H, "phi=(1+x)^2")
check("  phi=(1+x)^2: f = C(x) - 1", f == [0] + [cat(n) for n in range(1, N)])
check_lagrange([Fr(2), Fr(1)] + [Fr(0)] * (N - 2), H, "phi=2+x (phi(0) not a unit in Z)")
check_lagrange([Fr(0), Fr(1), Fr(3)] + [Fr(0)] * (N - 3), H, "phi=x+3x^2 (phi(0)=0, f=0)")
fz = lagrange_solution([Fr(0), Fr(1), Fr(3)] + [Fr(0)] * (N - 3))
check("  phi(0)=0 gives f = 0", fz == [0] * N)
check_lagrange([Fr(0)] * N, H, "phi=0")
# integrality over Z for phi = 2 + x: coefficients of f integers, n [x^n] H(f) integer
f2 = lagrange_solution([Fr(2), Fr(1)] + [Fr(0)] * (N - 2))
check("  phi=2+x: f has integer coefficients", all(x.denominator == 1 for x in f2), str(f2[:6]))
# power form, 1<=k<=n, and k=0, k>n
phi = [Fr(1), Fr(1), Fr(1)] + [Fr(0)] * (N - 3)
f = lagrange_solution(phi)
ok = all(n * pw(f, k)[n] == k * pw(phi, n)[n - k] for n in range(1, N) for k in range(1, n + 1))
check("power form n[x^n]f^k = k[x^(n-k)]phi^n, 1<=k<=n (Motzkin phi)", ok)
check("k=0 n>=1: n[x^n]f^0 = 0 = 0*...", all(pw(f, 0)[n] == 0 for n in range(1, N)))
