"""Checks for Layers 1 and 2 (inversion formulas, rational generating functions).

Every number quoted in the README Checks of Layers 1 and 2 is recomputed here from the
definitions. Run: python3 checks_layers_1_2.py
"""
from fractions import Fraction as Fr
from itertools import combinations
from math import comb, factorial
import sympy as sp


def powerset(s):
    s = list(s)
    for r in range(len(s) + 1):
        for c in combinations(s, r):
            yield frozenset(c)


print("== 1.1 subset inversion on a 3-element set ==")
X = frozenset(range(3))
f = {U: (len(U) + 1) ** 2 + (7 if 0 in U else 0) for U in powerset(X)}
g = {T: sum(f[U] for U in powerset(T)) for T in powerset(X)}
fr = {T: sum((-1) ** len(T - U) * g[U] for U in powerset(T)) for T in powerset(X)}
print("lower form recovers f:", fr == f)
gs = {T: sum(f[U] for U in powerset(X) if T <= U) for T in powerset(X)}
fs = {T: sum((-1) ** len(U - T) * gs[U] for U in powerset(X) if T <= U) for T in powerset(X)}
print("upper form recovers f:", fs == f)
# negative control: sign (-1)^{|U|} instead of (-1)^{|T \ U|}
fbad = {T: sum((-1) ** len(U) * g[U] for U in powerset(T)) for T in powerset(X)}
print("sign (-1)^|U| recovers f:", fbad == f, " value at full set:", fbad[X], "vs", f[X])
# g = 1 constant: f(T) = [T = empty]
one = {T: 1 for T in powerset(X)}
print("g == 1 gives f(T) = [T empty]:",
      all(sum((-1) ** len(T - U) * one[U] for U in powerset(T)) == (1 if not T else 0)
          for T in powerset(X)))

print("== 1.2 binomial inversion ==")
N = 8
a = [1] * N
b = [sum(comb(n, k) * a[k] for k in range(n + 1)) for n in range(N)]
print("a = 1 gives b =", b)
ainv = [sum((-1) ** (n - k) * comb(n, k) * b[k] for k in range(n + 1)) for n in range(N)]
print("inverse recovers a:", ainv)
abad = [sum(comb(n, k) * b[k] for k in range(n + 1)) for n in range(N)]
print("negative control, unsigned inverse:", abad)
# egf product: egf(1) * egf(1) = egf(2^n) ; ordinary convolution gives n + 1
conv = [sum(comb(n, k) * 1 * 1 for k in range(n + 1)) for n in range(N)]
print("binomial convolution of 1 and 1:", conv)
x = sp.symbols('x')
ser = sp.series(sp.exp(x) * sp.exp(x), x, 0, N).removeO()
print("n! [x^n] e^x e^x:", [sp.factorial(n) * ser.coeff(x, n) for n in range(N)])
print("ordinary convolution of 1 and 1 (negative control):", [n + 1 for n in range(N)])

print("== 1.3 derangements ==")
D = [1, 0]
for n in range(2, 10):
    D.append((n - 1) * (D[-1] + D[-2]))
print("D_0..D_9:", D)
print("sum_k C(n,k) D_k:", [sum(comb(n, k) * D[k] for k in range(n + 1)) for n in range(8)])
print("n!:", [factorial(n) for n in range(8)])
ser = sp.series(sp.exp(-x) / (1 - x), x, 0, 8).removeO()
print("n! [x^n] e^{-x}/(1-x):", [sp.factorial(n) * ser.coeff(x, n) for n in range(8)])
ser = sp.series(sp.exp(x) / (1 - x), x, 0, 8).removeO()
print("negative control n! [x^n] e^{x}/(1-x):", [sp.factorial(n) * ser.coeff(x, n) for n in range(8)])

print("== 1.4/1.5 divisor poset ==")


def mobius(n):
    r, p, m = 1, 2, n
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return 0
            r = -r
        p += 1
    if m > 1:
        r = -r
    return r


def divs(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def Icc(a, b):
    return [d for d in divs(b) if d % a == 0]


# Mobius function of the poset by the defining recursion mu(a,a)=1, sum_{a<=z<=b} mu(a,z)=0
def mu_poset(a, b):
    if b % a:
        return 0
    if a == b:
        return 1
    return -sum(mu_poset(a, z) for z in Icc(a, b) if z != b)


print("Icc 2 12:", Icc(2, 12), " Iic 12:", divs(12), " card", len(divs(12)))
print("2 <= 3 in divisor order:", 3 % 2 == 0, "; 2 <= 4:", 4 % 2 == 0)
for (m, n) in [(1, 1), (1, 6), (2, 12), (1, 12), (3, 5), (2, 8), (5, 30), (1, 30)]:
    print(f"mu({m},{n}) poset = {mu_poset(m, n)}, formula = {mobius(n // m) if n % m == 0 else 0}")
print("all m,n <= 60 agree:",
      all(mu_poset(m, n) == (mobius(n // m) if n % m == 0 else 0)
          for n in range(1, 61) for m in range(1, 61)))
# negative control: mu(m) * mu(n) style or mu(n) - mu(m)
print("negative control mu(1,12) vs moebius(12)*moebius(1)... mu(2,12)=", mu_poset(2, 12),
      " while moebius(12)=", mobius(12))
# arithmetic inversion recovered: g = sum_{d|n} f(d) ; f = id gives g = sigma
fn = lambda n: n
g = {n: sum(fn(d) for d in divs(n)) for n in range(1, 31)}
print("phi recovered from g(n) = n via sum_{d|n} mu(n/d) d:",
      [sum(mobius(n // d) * d for d in divs(n)) for n in range(1, 13)])
print("f recovered from sigma:", all(sum(mobius(n // d) * g[d] for d in divs(n)) == n
                                     for n in range(1, 31)))

print("== 2.1 rational generating functions ==")
# Q = 1 - x - x^2 , Fibonacci ; reverse Q = X^2 - X - 1 ; ofMonic: u(n+2) = u(n) + u(n+1)
fib = [0, 1]
for _ in range(10):
    fib.append(fib[-1] + fib[-2])
Q = sp.Poly(1 - x - x**2, x)
F = sum(fib[n] * x**n for n in range(12))
prod = sp.expand(Q.as_expr() * F)
print("(1 - x - x^2) * sum F_n x^n, terms below x^12:",
      sp.Poly(prod, x).as_expr().as_ordered_terms()[-3:], "...")
print("coefficients 0..11:", [prod.coeff(x, n) for n in range(12)])
print("reverse of 1 - x - x^2:", sp.Poly(sp.expand(x**2 * (1 - 1 / x - 1 / x**2)), x).all_coeffs())
# f(n) = 2^n with Q = 1 - 2x: P = 1 ; with P(x)=1+x, f = 2^n + 2^(n-1) for n >= 1
ser = sp.series((1 + x) / (1 - 2 * x), x, 0, 8).removeO()
print("(1+x)/(1-2x) coefficients:", [ser.coeff(x, n) for n in range(8)])
# negative control: Q = 1 - x - x^2 but P of degree 2 (= Q's degree): recurrence fails at n = 0
ser = sp.series((1 + x**2) / (1 - x - x**2), x, 0, 8).removeO()
c = [ser.coeff(x, n) for n in range(8)]
print("(1+x^2)/(1-x-x^2):", c, " c2 - c1 - c0 =", c[2] - c[1] - c[0])

print("== 2.3 polynomial case ==")
for r in range(0, 5):
    S = sum(sp.Integer(n**r) * x**n for n in range(40))
    pr = sp.expand((1 - x)**(r + 1) * S)
    cs = [pr.coeff(x, n) for n in range(38)]
    assert all(c == 0 for c in cs[r + 1:38])
    P = sum(cs[n] * x**n for n in range(r + 1))
    print(f"r={r}: P = {sp.Poly(P, x).as_expr() if P != 0 else 0}, P(1) = {P.subs(x, 1)}, "
          f"r! = {factorial(r)}")
# direct: (1-x)^{d+1} sum p(n) x^n truncated
for p in [lambda n: 3 * n**2 - n + 5, lambda n: n * (n - 1) // 2]:
    d = 2
    S = sum(sp.Integer(p(n)) * x**n for n in range(30))
    pr = sp.expand((1 - x)**(d + 1) * S)
    coeffs = [pr.coeff(x, n) for n in range(28)]
    print("numerator coefficients 0..5:", coeffs[:6], " zero from 3 to 27:",
          all(c == 0 for c in coeffs[3:28]), " P(1) =", sum(coeffs[:3]))
# forward differences
vals = [3 * n**2 - n + 5 for n in range(10)]
for k in range(4):
    print(f"Delta^{k} of 3n^2-n+5:", vals[:6])
    vals = [vals[i + 1] - vals[i] for i in range(len(vals) - 1)]
# negative control: f(n) = 2^n is not polynomial: (1-x)^3 sum 2^n x^n is not a polynomial
S = sum(sp.Integer(2**n) * x**n for n in range(20))
pr = sp.expand((1 - x)**3 * S)
print("(1-x)^3 sum 2^n x^n coefficients 0..8:", [pr.coeff(x, n) for n in range(9)])
# the eval_one theorem at p = X^2 + X: d = 2, lead 1, P(1) = 2
S = sum(sp.Integer(n * n + n) * x**n for n in range(30))
pr = sp.expand((1 - x)**3 * S)
print("p = n^2 + n: numerator", [pr.coeff(x, n) for n in range(4)], "P(1) =",
      sum(pr.coeff(x, n) for n in range(3)))

print("== 1.4 chain N: mu(y, x) ==")


def mu_chain(y, xx):
    if y > xx:
        return 0
    if y == xx:
        return 1
    return -sum(mu_chain(y, z) for z in range(y, xx))


print("mu(0, x) for x = 0..5:", [mu_chain(0, k) for k in range(6)])
g = [k * k + 3 for k in range(8)]
f = [sum(mu_chain(y, k) * g[y] for y in range(k + 1)) for k in range(8)]
print("f(x) = g(x) - g(x-1):", f == [g[0]] + [g[k] - g[k - 1] for k in range(1, 8)])

print("== 2.2 Q = (1-x)^2 ==")
ser = sp.series(1 / (1 - x)**2, x, 0, 8).removeO()
print("coefficients of 1/(1-x)^2:", [ser.coeff(x, n) for n in range(8)])

print("== 2.1 pre-review round 1 ==")
ser = sp.series((1 + x) / (1 - 2 * x - x**2), x, 0, 8).removeO()
c = [ser.coeff(x, n) for n in range(8)]
print("(1+x)/(1-2x-x^2):", c, " f(n+2) - 2f(n+1) - f(n):", [c[n + 2] - 2 * c[n + 1] - c[n] for n in range(6)])
ser = sp.series(1 / (1 - 2 * x), x, 0, 8).removeO()
print("1/(1-2x):", [ser.coeff(x, n) for n in range(8)])
ser = sp.series((1 + x) / (1 - 2 * x), x, 0, 8).removeO()
c = [ser.coeff(x, n) for n in range(8)]
print("(1+x)/(1-2x):", c, " f(1) - 2 f(0) =", c[1] - 2 * c[0])
# Q = 2 - x: reverse = 2x - 1 (natDegree 1), ofMonic: order 1, coeffs -(-1) = 1: u(n+1) = u(n)
Q = 2 - x
f1 = sum(x**n for n in range(10))
pr = sp.expand(Q * f1)
print("Q = 2 - x, f = 1: Q * sum x^n coefficients 0..5:", [pr.coeff(x, n) for n in range(6)],
      "(not a polynomial of degree < 1); f solves u(n+1) = u(n), the ofMonic recurrence of 2x - 1")
