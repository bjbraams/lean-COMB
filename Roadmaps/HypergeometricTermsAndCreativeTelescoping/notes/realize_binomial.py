# 4.2/4.3 Checks: the functions F on {0..N} x {-M..M} satisfying the reduced binomial relations
#   (n-k+1) F(n+1,k) = (n+1) F(n,k),  (k+1) F(n,k+1) = (n-k) F(n,k)
# form a 1-dimensional space spanned by C(n,k); and the factorial non-example of 4.2.
import sympy as sp
from math import comb, factorial
N, M = 6, 9
pts = [(n, k) for n in range(N + 1) for k in range(-M, M + 1)]
idx = {p: i for i, p in enumerate(pts)}
rows = []
for (n, k) in pts:
    if (n + 1, k) in idx:
        r = [0] * len(pts); r[idx[(n + 1, k)]] += n - k + 1; r[idx[(n, k)]] -= n + 1; rows.append(r)
    if (n, k + 1) in idx:
        r = [0] * len(pts); r[idx[(n, k + 1)]] += k + 1; r[idx[(n, k)]] -= n - k; rows.append(r)
ns = sp.Matrix(rows).nullspace()
print("nullspace dim", len(ns))
v = ns[0]; v = v / v[idx[(0, 0)]]
print("equals C(n,k):", all(v[idx[(n, k)]] == (comb(n, k) if 0 <= k <= n else 0) for (n, k) in pts))
# non-example: B(k)((k+1)!+1) = A(k)(k!+1) for k = 0..L with deg A, deg B <= d forces A = B = 0
d, L = 4, 30
A = sp.symbols('a0:%d' % (d + 1)); B = sp.symbols('b0:%d' % (d + 1))
eqs = [sum(B[i] * k**i for i in range(d + 1)) * (factorial(k + 1) + 1)
       - sum(A[i] * k**i for i in range(d + 1)) * (factorial(k) + 1) for k in range(L)]
print("only trivial (A, B) for deg <= 4:", sp.solve(eqs, A + B) == {s: 0 for s in A + B})
