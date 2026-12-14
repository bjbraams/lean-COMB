# Review 1, C01: which functions realize the data of (n + k)! and of (n + k)!/(n! k!).
# Data (n + k)!: P = 1, numerator (1, 1, 0), no denominator, z = 1.
import sympy as sp
from fractions import Fraction
from math import factorial, comb
n, k, l = sp.symbols('n k l')
def fr(l, d):  # factorialRatio: (l + d)!/l!
    if d >= 0:
        return sp.rf(l + 1, d)
    return 1 / sp.rf(l + d + 1, -d)
# shift ratios rho(s, t) = prod fr(a n + b k + c, a s + b t) (num) / (den)
def rho(num, den, s, t):
    r = sp.Integer(1)
    for (a, b, c) in num: r *= fr(a*n + b*k + c, a*s + b*t)
    for (a, b, c) in den: r /= fr(a*n + b*k + c, a*s + b*t)
    return sp.factor(sp.simplify(sp.expand_func(r)))
u, v = rho([(1, 1, 0)], [], 1, 0), rho([(1, 1, 0)], [], 0, 1)
print('(n+k)!: rho(1,0) =', u, ' rho(0,1) =', v)
assert sp.simplify(u - (n + k + 1)) == 0 and sp.simplify(v - (n + k + 1)) == 0
# reduced representations: P1 = P2 = n + k + 1, Q1 = Q2 = 1 (unique up to a unit).
# relations: F(n+1,k) = (n+k+1) F(n,k), F(n,k+1) = (n+k+1) F(n,k) on N x Z.
def classical(nn, kk): return Fraction(factorial(nn + kk)) if nn + kk >= 0 else Fraction(0)
bad = [(nn, kk) for nn in range(8) for kk in range(-12, 8)
       if classical(nn, kk + 1) != (nn + kk + 1) * classical(nn, kk)
       or classical(nn + 1, kk) != (nn + kk + 1) * classical(nn, kk)]
print('classical (n+k)! extended by 0 fails at', bad)
assert bad == [(nn, -nn - 1) for nn in range(8)]
print('at (n, -n-1): F(n, -n) = 0! = 1, (n+k+1) F(n,k) = 0 * 0 = 0')
# general solution: unknowns F(n,k) on a box, solve the linear relations.
N, Kmin, Kmax = 5, -9, 5
X = {(a, b): sp.Symbol(f'F_{a}_{b}'.replace('-', 'm')) for a in range(N + 1) for b in range(Kmin, Kmax + 1)}
eqs = []
for a in range(N + 1):
    for b in range(Kmin, Kmax + 1):
        if b + 1 <= Kmax: eqs.append(X[a, b + 1] - (a + b + 1) * X[a, b])
        if a + 1 <= N: eqs.append(X[a + 1, b] - (a + b + 1) * X[a, b])
sol = sp.solve(eqs, list(X.values()), dict=True)[0]
free = [s for s in X.values() if s not in sol]
print('free unknowns on the box:', free)
assert all(sol.get(X[a, b], X[a, b]) == 0 for a in range(N + 1) for b in range(Kmin, Kmax + 1) if a + b >= 0)
print('every solution vanishes where n + k >= 0: True')
# the nonzero solutions live on n + k < 0: F(n,k) = c (-1)^m / m!, m = -n-k-1
def neg(nn, kk):
    m = -nn - kk - 1
    return Fraction((-1) ** m, factorial(m)) if m >= 0 else Fraction(0)
assert all(neg(a, b + 1) == (a + b + 1) * neg(a, b) and neg(a + 1, b) == (a + b + 1) * neg(a, b)
           for a in range(8) for b in range(-14, 8))
print('F(n,k) = (-1)^m/m!, m = -n-k-1 >= 0 (0 elsewhere) realizes the data: True')
# (n+k)!/(n! k!)
u2, v2 = rho([(1, 1, 0)], [(1, 0, 0), (0, 1, 0)], 1, 0), rho([(1, 1, 0)], [(1, 0, 0), (0, 1, 0)], 0, 1)
print('(n+k)!/(n!k!): rho(1,0) =', u2, ' rho(0,1) =', v2)
assert sp.simplify(u2 - (n + k + 1)/(n + 1)) == 0 and sp.simplify(v2 - (n + k + 1)/(k + 1)) == 0
def B(nn, kk): return comb(nn + kk, kk) if kk >= 0 else 0
assert all((a + 1) * B(a + 1, b) == (a + b + 1) * B(a, b) and (b + 1) * B(a, b + 1) == (a + b + 1) * B(a, b)
           for a in range(10) for b in range(-14, 12))
print('C(n+k, k) extended by 0 for k < 0 realizes its data on n < 10, -14 <= k < 12: True')
