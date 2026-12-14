"""Numerical and symbolic checks for the HadamardProductsAndDFiniteSeries roadmap.

Run: python3 checks.py > checks.out
Every Check of README.md that states a number or an identity is recomputed here.
"""
from math import comb, factorial
from fractions import Fraction as Fr
import sympy as sp

x, y = sp.symbols('x y')
N = 14  # number of coefficients compared


def ser(expr, n=N, var=x):
    s = sp.series(expr, var, 0, n).removeO()
    return [sp.expand(s.coeff(var, k)) for k in range(n)]


def had(a, b):
    return [u * v for u, v in zip(a, b)]


def report(name, ok):
    print(("OK   " if ok else "FAIL ") + name)
    assert ok, name


# ---------------- Layer 1: Hadamard products and diagonals -----------------
report("1.1 (1+X)⊙(1+X) = 1+X, while (1+X)*(1+X) = 1+2X+X^2",
       had(ser(1 + x), ser(1 + x)) == ser(1 + x) and ser((1 + x) ** 2)[:3] == [1, 2, 1])
report("1.1 1/(1-2X) ⊙ 1/(1-3X) = 1/(1-6X)",
       had(ser(1 / (1 - 2 * x)), ser(1 / (1 - 3 * x))) == ser(1 / (1 - 6 * x)))
report("1.1 (1-X)^-2 ⊙ (1-X)^-2 = (1+X)/(1-X)^3  (coefficients (n+1)^2)",
       had(ser((1 - x) ** -2), ser((1 - x) ** -2)) == ser((1 + x) / (1 - x) ** 3)
       and ser((1 + x) / (1 - x) ** 3)[:4] == [1, 4, 9, 16])
f = sp.exp(x) / (1 - x)
report("1.1 (sum n X^n) ⊙ f = X f'  for f = e^X/(1-X)",
       had(list(range(N)), ser(f)) == ser(x * sp.diff(f, x)))
report("1.1 1 ⊙ f = C(f(0)), and mk 1 ⊙ f = f (identity is 1/(1-X), not 1)",
       had(ser(sp.Integer(1)), ser(f)) == [1] + [0] * (N - 1)
       and had([1] * N, ser(f)) == ser(f))
report("1.1 (sum c^n X^n) ⊙ f = f(cX) for c = 5",
       had([5 ** n for n in range(N)], ser(f)) == ser(f.subs(x, 5 * x)))
# hadamard with a monomial
report("1.1 (a X^3) ⊙ g = a g_3 X^3 for g = e^X, a = 7",
       had(ser(7 * x ** 3), ser(sp.exp(x))) == [0, 0, 0, sp.Rational(7, 6)] + [0] * (N - 4))


def biv(F, n=N):
    s = sp.series(sp.series(F, x, 0, n).removeO(), y, 0, n).removeO()
    P = sp.Poly(sp.expand(s), x, y)
    return lambda i, j: P.coeff_monomial(x ** i * y ** j)


def diag(F, n=N):
    c = biv(F, n)
    return [c(k, k) for k in range(n)]


report("1.2 diag(1/(1-x-y)) = C(2n,n)", diag(1 / (1 - x - y)) == [comb(2 * k, k) for k in range(N)])
report("1.2 diag(f(x) g(y)) = f ⊙ g for f = 1/(1-2x), g = e^y",
       diag(sp.exp(y) / (1 - 2 * x)) == had(ser(1 / (1 - 2 * x)), ser(sp.exp(x))))
report("1.2 diag(f(xy)) = f for f = 1/(1-3t)",
       diag(1 / (1 - 3 * x * y)) == ser(1 / (1 - 3 * x)))
report("1.2 diag(x) = 0, diag(y) = 0, but diag(x*y) = X: diag is not multiplicative",
       diag(x) == [0] * N and diag(y) == [0] * N and diag(x * y) == [0, 1] + [0] * (N - 2))
report("1.2 diag(1) = 1 in two variables", diag(sp.Integer(1)) == [1] + [0] * (N - 1))

# ---------------- Layer 2: rational series ---------------------------------
fib = [0, 1]
while len(fib) < N:
    fib.append(fib[-1] + fib[-2])
F2 = x * (1 - x) / ((1 + x) * (1 - 3 * x + x ** 2))
report("2.2 Fibonacci ⊙ Fibonacci = x(1-x)/((1+x)(1-3x+x^2))",
       [k * k for k in fib] == ser(F2))
report("2.2 denominator degree 3 <= 2*2", sp.degree((1 + x) * (1 - 3 * x + x ** 2), x) == 3)
# rationality with Q(0) = 0 denominator: x * (1/(1-x)) * ... Q = x - x^2, P = x
report("2.1 f = 1/(1-X): Q = X - X^2, P = X has Q(0) = 0; the reduced pair Q = 1 - X",
       sp.simplify(x / (x - x ** 2) - 1 / (1 - x)) == 0)

# ---------------- Layer 3: algebraic series ---------------------------------
cat = [comb(2 * k, k) // (k + 1) for k in range(N)]
C = (1 - sp.sqrt(1 - 4 * x)) / (2 * x)
report("3.1 Catalan series: x C^2 - C + 1 = 0", ser(x * C ** 2 - C + 1) == [0] * N and ser(C) == cat)
B = 1 / sp.sqrt(1 - 4 * x)
report("3.1 central binomial: (1-4x) B^2 = 1", ser((1 - 4 * x) * B ** 2) == [1] + [0] * (N - 1))
report("3.1 B' = 2B/(1-4x)", ser(sp.diff(B, x)) == ser(2 * B / (1 - 4 * x)))
report("3.1 1/C = 1 - x C", ser(1 / C) == ser(1 - x * C))
mot = [1, 1, 2, 4, 9, 21, 51, 127, 323, 835, 2188, 5798, 15511, 41835]
h = x ** 2 / (1 - x) ** 2
Mexpr = C.subs(x, h) / (1 - x)
report("3.1 Motzkin M = C(x^2/(1-x)^2)/(1-x)", ser(Mexpr) == mot)
report("3.1 Motzkin satisfies x^2 M^2 + (x-1) M + 1 = 0",
       ser(x ** 2 * Mexpr ** 2 + (x - 1) * Mexpr + 1) == [0] * N)

# ---------------- Layer 4: rational ⊙ algebraic, diagonals -----------------
report("4.1 1/(1-2X) ⊙ C = C(2X)", had(ser(1 / (1 - 2 * x)), cat) == ser(C.subs(x, 2 * x)))
report("4.1 C(2X) satisfies 2x y^2 - y + 1 = 0",
       ser(2 * x * C.subs(x, 2 * x) ** 2 - C.subs(x, 2 * x) + 1) == [0] * N)
report("4.1 (1-X)^-2 ⊙ C = (X C)'", had(ser((1 - x) ** -2), cat) == ser(sp.diff(x * C, x)))
# hadamard_mk_choose: m! (sum C(m+n,m) a^n X^n ⊙ g) = D^m (X^m g(aX)), m = 2, a = 3, g = C
m, a = 2, 3
lhs = [factorial(m) * comb(m + n, m) * a ** n * cat[n] for n in range(N)]
rhs = ser(sp.diff(x ** m * C.subs(x, a * x), x, m))
report("4.1 2! (sum C(n+2,2) 3^n X^n ⊙ C) = D^2 (X^2 C(3X))", lhs == rhs)
lhs0 = [comb(0 + n, 0) * a ** n * cat[n] for n in range(N)]
report("4.1 m = 0 case: (sum 3^n X^n) ⊙ C = C(3X)", lhs0 == ser(C.subs(x, 3 * x)))
# diagonals
Bd = diag(1 / (1 - x - y))
report("4.2 diag 1/(1-x-y) = (1-4x)^(-1/2)", Bd == ser(B))
D = diag(1 / (1 - x - y - x * y))
report("4.2 central Delannoy 1,3,13,63,321", D[:5] == [1, 3, 13, 63, 321])
report("4.2 (1-6x+x^2) D^2 = 1", ser((1 - 6 * x + x ** 2) * (1 / sp.sqrt(1 - 6 * x + x ** 2)) ** 2)
       == [1] + [0] * (N - 1) and D == ser(1 / sp.sqrt(1 - 6 * x + x ** 2)))
report("4.2 diag 1/(1 - xy) = 1/(1-x), rational", diag(1 / (1 - x * y)) == [1] * N)
# characteristic p: mod 2 the diagonal of 1/(1-x-y) is 1; mod 3 it is (1-x)^(-1/2)
report("4.2 mod 2: C(2n,n) = [n = 0]", [c % 2 for c in Bd] == [1] + [0] * (N - 1))
# mod 3: y^2 (1 - x) = 1 where y = sum C(2n,n) x^n mod 3
yy = [c % 3 for c in Bd]
sq = [sum(yy[i] * yy[k - i] for i in range(k + 1)) % 3 for k in range(N)]
prod = [(sq[k] - (sq[k - 1] if k else 0)) % 3 for k in range(N)]
report("4.2 mod 3: (1-x) y^2 = 1 for y = diag 1/(1-x-y)", prod == [1] + [0] * (N - 1))

# ---------------- Layer 5: P-recursive sequences ------------------------------
report("5.1 Catalan: (n+2) c(n+1) - (4n+2) c(n) = 0",
       all((n + 2) * cat[n + 1] - (4 * n + 2) * cat[n] == 0 for n in range(N - 1)))
H = [Fr(0)]
for n in range(1, N + 2):
    H.append(H[-1] + Fr(1, n))
report("5.1 harmonic numbers H(0)=0: (n+2)H(n+2) - (2n+3)H(n+1) + (n+1)H(n) = 0",
       all((n + 2) * H[n + 2] - (2 * n + 3) * H[n + 1] + (n + 1) * H[n] == 0 for n in range(N)))
fa = [factorial(n) for n in range(N + 1)]
report("5.1 n!: a(n+1) - (n+1) a(n) = 0", all(fa[n + 1] - (n + 1) * fa[n] == 0 for n in range(N)))
report("5.1 over ZMod 2, X^2 - X vanishes at every n", all((n * n - n) % 2 == 0 for n in range(50)))
report("5.1 over ZMod 3, X^3 - X vanishes at every n", all((n ** 3 - n) % 3 == 0 for n in range(50)))
# partial sums of 1/n! (shift) etc: shift of Catalan P-recursive: (n+3) c(n+2) - (4n+6) c(n+1) = 0
report("5.1 shifted Catalan b(n)=c(n+1): (n+3) b(n+1) - (4n+6) b(n) = 0",
       all((n + 3) * cat[n + 2] - (4 * n + 6) * cat[n + 1] == 0 for n in range(N - 2)))
# product (Hadamard) of P-recursive: c(n)^2 satisfies (n+2)^2 a(n+1) - (4n+2)^2 a(n) = 0
report("5.1 Catalan^2: (n+2)^2 a(n+1) - (4n+2)^2 a(n) = 0",
       all((n + 2) ** 2 * cat[n + 1] ** 2 - (4 * n + 2) ** 2 * cat[n] ** 2 == 0 for n in range(N - 1)))
# indicator of powers of two: gaps 2^k - 2^(k-1) - 1 grow
pw = [1 if (n & (n - 1)) == 0 and n > 0 else 0 for n in range(2 ** 10 + 1)]
report("5.1 indicator of powers of 2 has a run of 500 zeros before 1024",
       all(v == 0 for v in pw[513:1024]) and pw[1024] == 1)

# ---------------- D-finite basics --------------------------------------------
# characteristic p: the p-th derivative kills every series: (k+1)...(k+p) divisible by p
report("5.2 p | (k+1)(k+2)...(k+p) for p in {2,3,5,7}, k < 200",
       all(all(sp.prod([k + j for j in range(1, p + 1)]) % p == 0 for k in range(200))
           for p in [2, 3, 5, 7]))
e = sp.exp(x) + sp.exp(2 * x)
report("5.2 e^x + e^(2x): y'' - 3y' + 2y = 0", sp.simplify(sp.diff(e, x, 2) - 3 * sp.diff(e, x) + 2 * e) == 0)
q = sp.simplify(sp.diff(e, x) / e)
report("5.2 y'/y for e^x+e^(2x) is (1+2e^x)/(1+e^x), not rational",
       sp.simplify(q - (1 + 2 * sp.exp(x)) / (1 + sp.exp(x))) == 0 and q.has(sp.exp))
g = sp.exp(x) / (1 - x)
report("5.2 e^x/(1-x): (1-x) y' - (2-x) y = 0", sp.simplify((1 - x) * sp.diff(g, x) - (2 - x) * g) == 0)

# ---------------- Layer 6: closure theorems ------------------------------------
E = sp.exp(x / (1 - x))
report("6.3 exp(x/(1-x)): (1-x)^2 y' - y = 0", sp.simplify((1 - x) ** 2 * sp.diff(E, x) - E) == 0)
report("6.3 sec x = (1-t)^(-1) at t = 1 - cos x", sp.simplify(1 / (1 - (1 - sp.cos(x))) - sp.sec(x)) == 0)
report("6.3 cos: y'' + y = 0", sp.simplify(sp.diff(sp.cos(x), x, 2) + sp.cos(x)) == 0)
# Catalan: homogeneous second-order equation and order exactly 2
Cs = C
L2 = x * (1 - 4 * x) * sp.diff(Cs, x, 2) + (2 - 10 * x) * sp.diff(Cs, x) - 2 * Cs
report("6.2 Catalan: x(1-4x) C'' + (2-10x) C' - 2C = 0", ser(L2) == [0] * N)
inh = x * (1 - 4 * x) * sp.diff(Cs, x) + (1 - 2 * x) * Cs - 1
report("6.2 Catalan: x(1-4x) C' + (1-2x) C = 1", ser(inh) == [0] * N)
s = sp.symbols('s')  # s = sqrt(1-4x)
Cq = (1 - s) / (2 * x)
dC = sp.diff((1 - sp.sqrt(1 - 4 * x)) / (2 * x), x)
ratio = sp.simplify((dC / C).subs(sp.sqrt(1 - 4 * x), s))
num, den = sp.fraction(sp.together(ratio))
# write ratio as a + b s with a, b in Q(x): rationalize by s^2 = 1 - 4x
expr = sp.together(ratio)
ab = sp.simplify(sp.expand(expr.subs(s, s)))
# coefficient of s after reducing powers: multiply numerator and denominator by conjugate
conj = sp.Poly(den, s).as_expr().subs(s, -s)
nn = sp.expand(num * conj)
dd = sp.expand(den * conj)
red = lambda p: sp.Poly(p, s).as_expr().subs(s ** 2, 1 - 4 * x)


def reduce_s(p):
    P = sp.Poly(sp.expand(p), s)
    out = 0
    for (k,), c in P.terms():
        out += c * (1 - 4 * x) ** (k // 2) * s ** (k % 2)
    return sp.expand(out)


nn_r, dd_r = reduce_s(nn), reduce_s(dd)
report("6.2 denominator of C'/C after conjugation is free of s", sp.Poly(dd_r, s).degree() == 0)
bcoef = sp.simplify(sp.Poly(nn_r, s).coeff_monomial(s) / dd_r)
report("6.2 C'/C = a + b sqrt(1-4x) with b != 0, so C has no equation of order 1", bcoef != 0)
print("   b =", bcoef)
# algebraic degree of C is 2: bound d = 2 attained
# order of 1/sqrt(1-4x) is 1 < 2
report("6.2 B = (1-4x)^(-1/2): (1-4x) B' - 2B = 0 (order 1 <= degree 2)",
       ser((1 - 4 * x) * sp.diff(B, x) - 2 * B) == [0] * N)
# Hadamard closure check: e^x ⊙ e^x = sum x^n / n!^2 satisfies x y'' + y' - y = 0 (Bessel I0(2 sqrt x))
I = [Fr(1, factorial(n) ** 2) for n in range(N + 3)]
# coefficients of x y'' + y' - y at x^n: (n+1) n a(n+1) + (n+1) a(n+1) - a(n) = (n+1)^2 a(n+1) - a(n)
report("6.1 e^x ⊙ e^x: (n+1)^2 a(n+1) - a(n) = 0, i.e. x y'' + y' - y = 0",
       all((n + 1) ** 2 * I[n + 1] - I[n] == 0 for n in range(N)))
# README-specific instances
report("1.1 hadamard 1 (exp) = 1, and hadamard (mk 1) (exp) = exp",
       had(ser(sp.Integer(1)), ser(sp.exp(x))) == [1] + [0] * (N - 1)
       and had([1] * N, ser(sp.exp(x))) == ser(sp.exp(x)))
mot = ser((1 - x - sp.sqrt(1 - 2 * x - 3 * x ** 2)) / (2 * x ** 2))
report("3.1 Motzkin numbers begin 1, 1, 2, 4, 9, 21, 51", mot[:7] == [1, 1, 2, 4, 9, 21, 51])
report("1.1 bilinearity: hadamard((1-2X)^-1 + 5 (1-3X)^-1, exp) = exp(2X) + 5 exp(3X)",
       had(ser(1 / (1 - 2 * x) + 5 / (1 - 3 * x)), ser(sp.exp(x)))
       == ser(sp.exp(2 * x) + 5 * sp.exp(3 * x)))
report("1.2 linearity: diag(2/(1-x-y) + 3/(1-xy)) = 2 C(2n,n) + 3",
       diag(2 / (1 - x - y) + 3 / (1 - x * y)) == [2 * comb(2 * k, k) + 3 for k in range(N)])
report("6.3 y = 1 - cos X satisfies y''' + y' = 0",
       sp.simplify(sp.diff(1 - sp.cos(x), x, 3) + sp.diff(1 - sp.cos(x), x)) == 0)
report("6.3 (1-X)^-1 substituted into 1 - cos X is sec X",
       ser(1 / (1 - (1 - sp.cos(x)))) == ser(sp.sec(x)))
# 5.1 checks of the D-finite / P-recursive equivalence
E = [Fr(1, factorial(n)) for n in range(N + 2)]
report("5.1 exp: (n+1) a(n+1) - a(n) = 0", all((n + 1) * E[n + 1] - E[n] == 0 for n in range(N)))
report("5.1 exp: y' - y = 0", sp.simplify(sp.diff(sp.exp(x), x) - sp.exp(x)) == 0)
F = [factorial(n) for n in range(22)]
# x^2 y' + (x - 1) y = -1: coefficient of x^m is (m-1) a(m-1) + a(m-1) - a(m) = m a(m-1) - a(m), m >= 1; m = 0: -a0 = -1
report("5.1 sum n! x^n: x^2 y' + (x-1) y = -1 through x^19",
       -F[0] == -1 and all(m * F[m - 1] - F[m] == 0 for m in range(1, 20)))
# x^2 y'' + (3x - 1) y' + y: coefficient of x^m is m(m-1) a_m + 3 m a_m - (m+1) a_(m+1) + a_m
report("5.1 sum n! x^n: x^2 y'' + (3x-1) y' + y = 0 through x^18",
       all((m * (m - 1) + 3 * m + 1) * F[m] - (m + 1) * F[m + 1] == 0 for m in range(19)))
r2 = sp.sqrt(2)
yy = 1 / (1 - r2 * x)
report("5.1 (1 - sqrt2 X)^-1: (2X^2 - 1) y'' + 8X y' + 4y = 0",
       sp.simplify((2 * x ** 2 - 1) * sp.diff(yy, x, 2) + 8 * x * sp.diff(yy, x) + 4 * yy) == 0)
report("5.1 sqrt2^n: a(n+2) - 2 a(n) = 0",
       all(sp.simplify(r2 ** (n + 2) - 2 * r2 ** n) == 0 for n in range(20)))
print("all checks passed")
