"""Recompute every numerical Check of the FiniteOperatorCalculus README.

Exact arithmetic with sympy. Run: python3 checks.py > checks.out
"""
from sympy import (symbols, Rational, factorial, binomial, exp, log, series, expand, Poly,
                   diff, simplify, ff, rf, bernoulli, hermite, S, sqrt)
from sympy.functions.combinatorial.numbers import stirling

x, y, t, z, a, u = symbols('x y t z a u')
N = 7


def taylor_coeffs(expr, var, n):
    s = series(expr, var, 0, n + 1).removeO()
    return [expand(s.coeff(var, k)) for k in range(n + 1)]


def f_of_D(fcoeffs, p):
    """f(D) p = sum_k f_k D^k p."""
    out = 0
    for k, c in enumerate(fcoeffs):
        out += c * diff(p, x, k)
    return expand(out)


def sheffer(g, phi, n):
    """n! [t^n] g(t) exp(x phi(t))."""
    return [expand(factorial(k) * c) for k, c in enumerate(taylor_coeffs(g * exp(x * phi), t, n))]


def ok(name, cond):
    print(f"{'PASS' if cond else 'FAIL'}  {name}")
    assert cond, name


def nok(name, cond):
    """Negative control: the property must fail."""
    print(f"{'PASS' if not cond else 'FAIL'}  (negative) {name}")
    assert not cond, name


# Layer 1 -----------------------------------------------------------------
fexp = taylor_coeffs(exp(t), t, N)
p = 3 * x**4 - x + 2
ok("1.1 e^D p = p(x+1)", f_of_D(fexp, p) == expand(p.subs(x, x + 1)))
ok("1.1 (2t+t^2)(D) applied to x^3 is 6x^2+6x",
   f_of_D([0, 2, 1], x**3) == expand(6 * x**2 + 6 * x))
fsin = taylor_coeffs(log(1 + t), t, N)
ok("1.1 (f(D) x^k)(0) = k! f_k for f = log(1+t), k=0..6",
   all(f_of_D(fsin, x**k).subs(x, 0) == factorial(k) * fsin[k] for k in range(N)))
ok("1.1 Leibniz f(D)(x q) = x f(D) q + f'(D) q, f = e^{2t}/(1-t), q = x^3 - x",
   (lambda f, fp, q: f_of_D(f, expand(x * q)) == expand(x * f_of_D(f, q) + f_of_D(fp, q)))(
       taylor_coeffs(exp(2 * t) / (1 - t), t, N),
       taylor_coeffs(diff(exp(2 * t) / (1 - t), t), t, N), x**3 - x))
# indicator of an operator that is not shift-invariant: multiplication by x
ind_mulx = [Rational(1, factorial(k)) * expand(x * x**k).subs(x, 0) for k in range(N)]
ok("1.3 indicator of multiplication by x is 0", all(c == 0 for c in ind_mulx))
nok("1.3 multiplication by x is f(D) for its indicator", expand(x * x) == f_of_D(ind_mulx, x))
nok("1.3 multiplication by x commutes with D", expand(diff(x * x**2, x)) == expand(x * diff(x**2, x)))
# indicator of Delta = E - I is e^t - 1
delta = lambda q: expand(q.subs(x, x + 1) - q)
ind_delta = [Rational(1, factorial(k)) * delta(x**k).subs(x, 0) for k in range(N)]
ok("1.2 indicator of Delta is e^t - 1", ind_delta == taylor_coeffs(exp(t) - 1, t, N)[:N])
ok("1.3 f(D) invertible: 1/(1 - t) acting on x^3 is x^3+3x^2+6x+6",
   f_of_D(taylor_coeffs(1 / (1 - t), t, N), x**3) == expand(x**3 + 3 * x**2 + 6 * x + 6))
nok("1.3 t(D) = D is invertible: D kills 1", diff(S(1), x) != 0)

# Layer 2 -----------------------------------------------------------------
g = 1 / (1 - 2 * t)
phi = 3 * t + t**2
s = sheffer(g, phi, N)
ok("2.1 deg s_n = n, leading coeff g(0) phi'(0)^n = 3^n",
   all(Poly(s[n], x).degree() == n and Poly(s[n], x).LC() == 3**n for n in range(N)))
ok("2.1 s_n(0) = n! [t^n] g = n! 2^n",
   all(s[n].subs(x, 0) == factorial(n) * 2**n for n in range(N)))
nok("2.1 degree n when phi'(0) = 0 (phi = t^2)",
    all(Poly(sheffer(S(1), t**2, 3)[n], x).degree() == n for n in range(1, 4)))
# coefficients are exponential Riordan array entries n!/k! [t^n] g phi^k
ok("2.2 coeff x^k of s_n = n!/k! [t^n] g phi^k",
   all(Poly(s[n], x).coeff_monomial(x**k) ==
       factorial(n) / factorial(k) * taylor_coeffs(g * phi**k, t, n)[n]
       for n in range(N) for k in range(n + 1)))
ok("2.2 s(1, t) = x^n", sheffer(S(1), t, N) == [x**n for n in range(N + 1)])
sig = exp(t) - 1
lhs = [f_of_D(taylor_coeffs(sig, t, N), s[n]) for n in range(N)]
rhs = sheffer(g * sig.subs(t, phi), phi, N)
ok("2.3 sigma(D) s(g,phi) = s(g sigma(phi), phi), sigma = e^t - 1", lhs == rhs[:N])
s_tg = sheffer(t * g, phi, N)
ok("2.3 s_{n+1}(t g, phi) = (n+1) s_n(g, phi)",
   all(s_tg[n + 1] == expand((n + 1) * s[n]) for n in range(N)))

# Layer 3 -----------------------------------------------------------------
def is_basic(Qf, pseq, n=N):
    return (pseq[0] == 1 and all(Poly(pseq[k], x).degree() == k for k in range(n))
            and all(pseq[k].subs(x, 0) == 0 for k in range(1, n))
            and all(expand(Qf(pseq[k + 1]) - (k + 1) * pseq[k]) == 0 for k in range(n - 1)))


falling = [expand(ff(x, n)) for n in range(N + 1)]
rising = [expand(rf(x, n)) for n in range(N + 1)]
touchard = [expand(sum(stirling(n, k) * x**k for k in range(n + 1))) for n in range(N + 1)]
nabla = lambda q: expand(q - q.subs(x, x - 1))
logD = lambda q: f_of_D(taylor_coeffs(log(1 + t), t, N + 1), q)
ok("3.4 Delta: (x)_n basic, Delta x = 1", is_basic(delta, falling) and delta(x) == 1)
ok("3.4 nabla: x^(n) basic, nabla x = 1", is_basic(nabla, rising) and nabla(x) == 1)
ok("3.4 log(1+D): Touchard basic", is_basic(logD, touchard))
ok("3.4 T_4 = x^4 + 6x^3 + 7x^2 + x", touchard[4] == expand(x**4 + 6 * x**3 + 7 * x**2 + x))
ok("3.4 T_n(1) = Bell numbers 1,1,2,5,15,52,203",
   [touchard[n].subs(x, 1) for n in range(7)] == [1, 1, 2, 5, 15, 52, 203])
nok("3.4 (x)_n basic for nabla", is_basic(nabla, falling))
# 3.2: basic sequence of f(D) is s(1, fbar)
f = 2 * t + t**2          # fbar = sqrt(1+t) - 1
fbar = sqrt(1 + t) - 1
ok("3.2 fbar(f(t)) = t", simplify(series(fbar.subs(t, f), t, 0, 8).removeO() - t) == 0)
pb = sheffer(S(1), fbar, N)
ok("3.2 s(1, fbar) is basic for f(D), f = 2t + t^2, f'(0) = 2",
   is_basic(lambda q: f_of_D([0, 2, 1], q), pb))
ok("3.2 p_1 = x/2, p_2 = x^2/4 - x/4",
   pb[1] == x / 2 and pb[2] == expand(x**2 / 4 - x / 4))
# 3.1 delta operator properties
nok("3.1 D^2 is a delta operator: D^2 x = 0 is not a unit", diff(x, x, 2) != 0)
ok("3.1 Delta lowers degree by one on x^5", Poly(delta(x**5), x).degree() == 4)
ok("3.1 Delta kills constants", delta(S(7)) == 0)

def binomial_type(pseq, n=N):
    return all(expand(pseq[m].subs(x, x + y) -
                      sum(binomial(m, k) * pseq[k] * pseq[m - k].subs(x, y)
                          for k in range(m + 1))) == 0 for m in range(n))


ok("3.3 binomial type: x^n, (x)_n, x^(n), Touchard, s(1,fbar)",
   all(binomial_type(q) for q in [[x**n for n in range(N + 1)], falling, rising, touchard, pb]))
nok("3.3 binomial type: x^n + 1", binomial_type([x**n + 1 for n in range(N + 1)]))
herm = [expand(hermite(n, x / sqrt(2)) * 2**(-Rational(n, 2))) for n in range(N + 1)]
ok("3.3 He_2 = x^2 - 1", herm[2] == x**2 - 1)
nok("3.3 binomial type: probabilists' Hermite He_n", binomial_type(herm))
nok("3.3 binomial type: (x+1)^n", binomial_type([expand((x + 1)**n) for n in range(N + 1)]))

# Layer 4 -----------------------------------------------------------------
sh = sheffer(1 / (1 + t), log(1 + t), N)   # Sheffer for D' = e^D - 1 = Delta
ok("4.1 Sheffer identity s_n(x+y) = sum C(n,k) s_k(x) p_{n-k}(y), Delta, g = 1/(1+t)",
   all(expand(sh[m].subs(x, x + y) -
              sum(binomial(m, k) * sh[k] * falling[m - k].subs(x, y) for k in range(m + 1))) == 0
       for m in range(N)))
# s_n = (x - 1)_n; S s_n = p_n with S = sigma(D), sigma(fbar) = 1/g, sigma = e^t: S = E
ok("4.1 s(1/(1+t), log(1+t)) = (x - 1)_n", all(sh[n] == expand(ff(x - 1, n)) for n in range(N)))
ok("4.1 E s_n = (x)_n for s = s(1/(1+t), log(1+t))",
   all(expand(sh[n].subs(x, x + 1)) == falling[n] for n in range(N)))
ok("4.1 Delta s_{n+1} = (n+1) s_n", all(delta(sh[n + 1]) == expand((n + 1) * sh[n])
                                        for n in range(N)))
nok("4.1 s is basic for Delta (s_1(0) = -1)", is_basic(delta, sh))
bern = [expand(bernoulli(n, x)) for n in range(N + 1)]

def appell_binomial(sq, n=N):
    return all(expand(sq[m] - sum(binomial(m, k) * sq[k].subs(x, 0) * x**(m - k)
                                  for k in range(m + 1))) == 0 for m in range(n))


ok("4.2 Bernoulli: B_n' = n B_{n-1} and binomial form",
   all(diff(bern[n + 1], x) == expand((n + 1) * bern[n]) for n in range(N)) and appell_binomial(bern))
ok("4.2 He_n Appell binomial form", appell_binomial(herm))
ok("4.2 B_n(0) = 1, -1/2, 1/6, 0, -1/30", [bern[n].subs(x, 0) for n in range(5)]
   == [1, Rational(-1, 2), Rational(1, 6), 0, Rational(-1, 30)])
nok("4.2 (x)_n Appell", appell_binomial(falling))
sz = [S(0)] + [x**n for n in range(1, N + 1)]
nok("4.2 binomial form with s_0 = 0 (degree of s_n fails)",
    all(Poly(expand(sum(binomial(m, k) * sz[k].subs(x, 0) * x**(m - k)
                        for k in range(m + 1))), x).degree() == m for m in range(1, 4)))

# Layer 5 -----------------------------------------------------------------
# expansion: E^a = sum a^{(k)}... check E^1 = sum_k (E (x)_k)(0)/k! Delta^k  (Newton)
def delta_pow(q, k):
    for _ in range(k):
        q = delta(q)
    return q


r = x**4 - 2 * x
ok("5.1 Newton: r(x+a) = sum_k (a)_k / k! Delta^k r, a = 5/2",
   expand(r.subs(x, x + Rational(5, 2))) ==
   expand(sum(ff(Rational(5, 2), k) / factorial(k) * delta_pow(r, k) for k in range(5))))
ok("5.1 (5/2)_k nonzero for k <= 4", all(ff(Rational(5, 2), k) != 0 for k in range(5)))
ok("5.1 D = sum_k (D (x)_k)(0)/k! Delta^k on x^4 (log(1+Delta) = D)",
   expand(diff(r, x)) == expand(sum(diff(falling[k], x).subs(x, 0) / factorial(k) * delta_pow(r, k)
                                    for k in range(5))))
ok("5.1 (D(x)_k)(0) = (-1)^{k-1}(k-1)!", all(diff(falling[k], x).subs(x, 0) ==
                                            (-1)**(k - 1) * factorial(k - 1) for k in range(1, 7)))
# Pincherle
pinch = lambda Top, q: expand(Top(expand(x * q)) - x * Top(q))
ok("5.2 Delta' = E (Pincherle of e^t - 1 is e^t)",
   all(pinch(delta, x**k) == expand((x + 1)**k) for k in range(N)))
ok("5.2 D' = I", all(pinch(lambda q: diff(q, x), x**k) == x**k for k in range(N)))
nok("5.2 (D^2)' is invertible: (D^2)' = 2D kills 1", pinch(lambda q: diff(q, x, 2), S(1)) != 0)
# Abel
def abel(n, zz=z):
    return S(1) if n == 0 else expand(x * (x - n * zz)**(n - 1))


ab = [abel(n) for n in range(N + 1)]
DEz = lambda q: expand(diff(q.subs(x, x + z), x))
ok("5.4 Abel basic for D E^z", is_basic(DEz, ab))
ok("5.4 A_3(x;z) = x^3 - 6z x^2 + 9z^2 x", ab[3] == expand(x**3 - 6 * z * x**2 + 9 * z**2 * x))
ok("5.4 Abel binomial type", binomial_type(ab))
ok("5.4 (x - nz)^n: D E^z s_n = n s_{n-1}",
   all(DEz(expand((x - n * z)**n)) == expand(n * (x - (n - 1) * z)**(n - 1)) for n in range(1, N)))
ok("5.4 Abel identity (x+y)^n = sum C(n,k) A_k(x) (y+kz)^{n-k}, n <= 6",
   all(expand((x + y)**n - sum(binomial(n, k) * ab[k] * (y + k * z)**(n - k)
                               for k in range(n + 1))) == 0 for n in range(N)))
ok("5.4 Abel identity at x=1, y=2, z=3, n=4: both sides 81",
   sum(binomial(4, k) * ab[k].subs({x: 1, z: 3}) * (2 + 3 * k)**(4 - k) for k in range(5)) == 81)
nok("5.4 Abel polynomials basic for D (z = 1)", is_basic(lambda q: diff(q, x),
                                                     [abel(n, 1) for n in range(N + 1)]))
# transfer: p_{n+1} = x P^{-(n+1)} x^n with P = E^z, so P^{-(n+1)} x^n = (x - (n+1) z)^n
ok("5.3 transfer p_{n+1} = x E^{-(n+1)z} x^n for Abel",
   all(ab[n + 1] == expand(x * (x - (n + 1) * z)**n) for n in range(N)))
# p_n = Q' P^{-(n+1)} x^n, Q = D E^z, Q' = E^z + z D E^z
Qp = lambda q: expand(q.subs(x, x + z) + z * diff(q, x).subs(x, x + z))
ok("5.3 transfer p_n = Q' P^{-(n+1)} x^n for Abel",
   all(ab[n] == Qp(expand((x - (n + 1) * z)**n)) for n in range(N)))
# recurrence p_{n+1} = x (Q')^{-1} p_n; Q' = (1 + zt) e^{zt} so (Q')^{-1} = e^{-zt}/(1+zt)
Qpinv = taylor_coeffs(exp(-z * t) / (1 + z * t), t, N + 1)
ok("5.3 recurrence p_{n+1} = x (Q')^{-1} p_n for Abel",
   all(ab[n + 1] == expand(x * f_of_D(Qpinv, ab[n])) for n in range(N)))
# transfer for f = 2t + t^2: P = 2 + D, p_{n+1} = x (2+D)^{-(n+1)} x^n
ok("5.3 transfer for f = 2t + t^2",
   all(pb[n + 1] == expand(x * f_of_D(taylor_coeffs((2 + t)**(-(n + 1)), t, n + 1), x**n))
       for n in range(N)))

# Layer 6 -----------------------------------------------------------------
def umbral(r_seq, s_seq, n):
    P = Poly(r_seq[n], x)
    return expand(sum(c * s_seq[m[0]] for m, c in zip(P.monoms(), P.coeffs())))


# umbral composition of Touchard with falling factorials gives x^n (S(n,k) connection)
ok("6.1 Touchard o (x)_n = x^n", all(umbral(touchard, falling, n) == x**n for n in range(N)))
ok("6.1 identity: x^n o s = s", all(umbral([x**n for n in range(N + 1)], sh, n) == sh[n]
                                     for n in range(N)))
g1, f1, h1, l1 = 1 / (1 - t), t + t**2, exp(t), 2 * t
lhs = [umbral(sheffer(g1, f1, N), sheffer(h1, l1, N), n) for n in range(N)]
rhs = sheffer(g1 * h1.subs(t, f1), l1.subs(t, f1), N)
ok("6.2 s(g,f) o s(h,l) = s(g h(f), l(f))", lhs == rhs[:N])
nok("6.2 s(g,f) o s(h,l) = s(h g(l), f(l)) (wrong order)",
    lhs == sheffer(h1 * g1.subs(t, l1), f1.subs(t, l1), N)[:N])
# 6.4: Appell / binomial type membership
ok("6.4 s(1, e^t - 1) (Touchard) binomial type", binomial_type(sheffer(S(1), exp(t) - 1, N)))
nok("6.4 s(e^t, e^t - 1) binomial type", binomial_type(sheffer(exp(t), exp(t) - 1, N)))
ok("6.4 s(t/(e^t-1), t) = Bernoulli is Appell",
   sheffer(t / (exp(t) - 1), t, N) == bern)
nok("6.4 s(1, t + t^2) Appell", appell_binomial(sheffer(S(1), t + t**2, N)))
# Appell composition commutes
A1, A2 = sheffer(exp(2 * t), t, N), sheffer(1 / (1 - t), t, N)
ok("6.4 Appell umbral composition commutes",
   all(umbral(A1, A2, n) == umbral(A2, A1, n) for n in range(N)))
# 6.5 connection constants: p basic for f(D), q basic for h(D): c = [1, h(fbar)]
def conn(fbar_, h_, n):
    return [[factorial(m) / factorial(k) * taylor_coeffs(h_.subs(t, fbar_)**k, t, m)[m]
             for k in range(m + 1)] for m in range(n)]


c = conn(t, exp(t) - 1, N)      # x^n in terms of (x)_k: Stirling 2nd kind
ok("6.5 x^n = sum S(n,k) (x)_k, c_{n,k} = S(n,k)",
   all(c[n][k] == stirling(n, k) for n in range(N) for k in range(n + 1)))
c = conn(log(1 + t), t, N)      # (x)_n in terms of x^k: signed Stirling 1st kind
ok("6.5 (x)_n = sum s(n,k) x^k", all(c[n][k] == stirling(n, k, kind=1, signed=True)
                                     for n in range(N) for k in range(n + 1)))
c = conn(-log(1 - t), exp(t) - 1, N)   # rising in terms of falling: Lah
ok("6.5 x^(n) = sum L(n,k) (x)_k, L(n,k) = C(n-1,k-1) n!/k!",
   all(c[n][k] == (binomial(n - 1, k - 1) * factorial(n) / factorial(k) if k >= 1 else
                   (1 if n == 0 else 0)) for n in range(N) for k in range(n + 1)))
ok("6.5 L(4,2) = 36, S(5,3) = 25, s(5,2) = -50",
   conn(-log(1 - t), exp(t) - 1, 5)[4][2] == 36 and stirling(5, 3) == 25
   and stirling(5, 2, kind=1, signed=True) == -50)
ok("6.5 connection reconstructs: x^(4) = sum L(4,k)(x)_k",
   expand(sum(conn(-log(1 - t), exp(t) - 1, 5)[4][k] * falling[k] for k in range(5))) == rising[4])

# Additional README numbers -------------------------------------------------
sq = sheffer(S(1), t**2, 3)
ok("2.1 phi = t^2: s_1 = 0, s_2 = 2x", sq[1] == 0 and sq[2] == 2 * x)
ok("2.2 ordinary array (1, e^t - 1) entry (2,1) is 1/2, S(2,1) = 1",
   taylor_coeffs(exp(t) - 1, t, 2)[2] == Rational(1, 2) and stirling(2, 1) == 1)
ok("3.2 nabla(x^2 - x) = 2x - 2", nabla(x**2 - x) == 2 * x - 2)
nok("3.4 Touchard basic for D", is_basic(lambda q: diff(q, x), touchard))
ok("3.4 D T_2 = 2x + 1", diff(touchard[2], x) == 2 * x + 1)
ok("4.2 D (x)_2 = 2x - 1", diff(falling[2], x) == 2 * x - 1)
ok("5.4 D A_2(x;1) = 2x - 2", diff(abel(2, 1), x) == 2 * x - 2)
ok("5.1 Taylor: r(x+a) = sum a^k/k! D^k r",
   expand(r.subs(x, x + a)) == expand(sum(a**k / factorial(k) * diff(r, x, k) for k in range(5))))
shifted = [expand((x + 1)**n) for n in range(N + 1)]
ok("6.1 (x)_n o (x+1)^n has second term x^2 + x", umbral(falling, shifted, 2) == x**2 + x)
ok("6.1 (x+1)^n o (x)_n has second term x^2 + x + 1", umbral(shifted, falling, 2) == x**2 + x + 1)
ok("6.3 (1, t) maps to x^n", sheffer(S(1), t, N) == [x**n for n in range(N + 1)])
ok("6.5 wrong order [1, f(hbar)] for f = t, h = e^t - 1 gives s(n,k)",
   all(conn(t, log(1 + t), N)[n][k] == stirling(n, k, kind=1, signed=True)
       for n in range(N) for k in range(n + 1)))

# Pre-review round 1 additions ---------------------------------------------
sv = symbols('s')
ok("3.3 over Q[s]: (s x)^n is of binomial type", binomial_type([expand((sv * x)**n) for n in range(N + 1)]))
ok("3.3 over Q[s]: coefficient of x in p_1 is s (not a unit)", Poly(sv * x, x).coeff_monomial(x) == sv)
# Q x Q: componentwise; second component of (1,0) x^n is 0, first is x^n: both binomial type
ok("3.3 over Q x Q: (1,0)x^n componentwise binomial type (x^n and 0)",
   binomial_type([x**n for n in range(N + 1)]) and binomial_type([S(0)] * (N + 1)))
print("all checks passed")
