# Checks added or changed in answer to the pre-review (C04, F01, F02, F04).
from itertools import product, combinations
from math import comb, factorial
import sympy as sp

# F01: coefficient of x^{n+d+1} in (1-x)^{d+1} sum f(n) x^n equals Delta^{d+1} f(n)
x = sp.symbols('x')
for d in range(0, 4):
    f = lambda n: n**3 + 2*n
    S = sum(f(n)*x**n for n in range(30))
    c = sp.Poly(sp.expand((1-x)**(d+1)*S), x)
    for n in range(0, 5):
        lhs = c.coeff_monomial(x**(n+d+1))
        delta = sum((-1)**(d+1-j)*comb(d+1, j)*f(n+j) for j in range(d+2))
        assert lhs == delta, (d, n, lhs, delta)
print("F01: coefficient = Delta^{d+1} f(n), no sign, d = 0..3")

# F02: f = 1, d = 1: (1-x)^2 sum x^n = 1 - x, P(1) = 0
print("F02: (1-x)^2/(1-x) =", sp.simplify((1-x)**2/(1-x)), " P(1) = 0")

# Polygon diagonals and crossing
def is_diag(N, i, j): return i + 2 <= j and not (i == 0 and j + 1 == N)
def crosses(d, e): return (d[0] < e[0] < d[1] < e[1]) or (e[0] < d[0] < e[1] < d[1])
print("pentagon diagonals:", [(i, j) for i in range(5) for j in range(5) if is_diag(5, i, j)])
print("(0,1) diagonal in pentagon?", is_diag(5, 0, 1))
print("crosses (0,2),(1,3):", crosses((0, 2), (1, 3)))
print("crosses (0,2),(0,3):", crosses((0, 2), (0, 3)))
print("hexagon: (0,4),(1,3) diagonals?", is_diag(6, 0, 4), is_diag(6, 1, 3), "cross?", crosses((0, 4), (1, 3)))

# Labelled trees n^{n-2}, and (n-1) * free trees
free = [1, 1, 1, 2, 3, 6, 11]
edge = [0, 1, 1, 3, 6, 16, 37]
print("n^{n-2}, n=1..5:", [n**(n-2) if n >= 2 else 1 for n in range(1, 6)])
print("(n-1)*free, n=1..5:", [(n-1)*free[n-1] for n in range(1, 6)], "edge-rooted:", edge[:5])

# Labelled classes: Z + Z, Z * Z
Z = lambda n: 1 if n == 1 else 0
print("(Z+Z).count 0..3:", [2*Z(n) for n in range(4)])
print("(Z*Z).count 0..3:", [sum(comb(n, k)*Z(k)*Z(n-k) for k in range(n+1)) for n in range(4)])

# Unlabelled: atom + atom, atom x atom, A x one(size 0)
atom = [0, 1, 0, 0, 0]
print("(atom+atom):", [2*a for a in atom])
print("(atom x atom):", [sum(atom[k]*atom[n-k] for k in range(n+1)) for n in range(5)])

# Dyck words: peaks and valleys
def dyck(n):
    for w in product('UD', repeat=2*n):
        h = 0; ok = True
        for s in w:
            h += 1 if s == 'U' else -1
            if h < 0: ok = False; break
        if ok and h == 0: yield ''.join(w)
peaks = lambda w: sum(1 for a, b in zip(w, w[1:]) if a + b == 'UD')
valleys = lambda w: sum(1 for a, b in zip(w, w[1:]) if a + b == 'DU')
print("peaks UD, UUDD, UDUD:", peaks('UD'), peaks('UUDD'), peaks('UDUD'), " valleys UDUD:", valleys('UDUD'))
print("valley distribution n=4:", [sum(1 for w in dyck(4) if valleys(w) == k) for k in range(4)])

# Narayana quadratic
t = sp.symbols('t')
def nar(n, k):
    if k == 0: return 1 if n == 0 else 0
    return comb(n, k)*comb(n, k-1)//n
M = 10
G = sum(nar(n, k)*x**n*t**k for n in range(M) for k in range(n+1))
F = G - 1
Q = sp.expand(x*F**2 + (x*t + x - 1)*F + x*t)
low = [sp.expand(Q.coeff(x, j)) for j in range(M)]
print("quadratic coefficients x^0..x^9 all zero:", all(c == 0 for c in low))

# Derangement series check: n! [x^n] e^{-x}/(1-x)
s = sp.series(sp.exp(-x)/(1-x), x, 0, 10).removeO()
print("n! [x^n] e^{-x}/(1-x):", [sp.factorial(n)*s.coeff(x, n) for n in range(10)])
