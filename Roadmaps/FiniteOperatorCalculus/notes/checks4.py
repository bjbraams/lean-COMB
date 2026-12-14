# Second pre-review fix round: numbers and controls added or split in the README.
from sympy import symbols, diff, expand, series, exp, log, sqrt, factorial, ff, Rational, Poly, binomial
x, t = symbols('x t')
N = 6
def ok(name, cond):
    print(("ok   " if cond else "FAIL ") + name)
    assert cond
def sheffer(g, phi, n):
    s = series(g * exp(x * phi), t, 0, n + 2).removeO()
    return expand(factorial(n) * s.coeff(t, n))
def E(a, p):
    return expand(p.subs(x, x + a))

# 2.1 Checks, one value per bullet
g, phi = 1 / (1 - 2*t), 3*t + t**2
ok("2.1 s0 = 1", sheffer(g, phi, 0) == 1)
ok("2.1 s1 = 3x + 2", sheffer(g, phi, 1) == 3*x + 2)
ok("2.1 s2 = 9x^2 + 14x + 8", sheffer(g, phi, 2) == expand(9*x**2 + 14*x + 8))

# 3.2 Checks: f = 2t + t^2, fbar = sqrt(1+t) - 1
fbar = sqrt(1 + t) - 1
p = [sheffer(1, fbar, n) for n in range(N + 2)]
def fD(q):  # (2t + t^2)(D)
    return expand(2*diff(q, x) + diff(q, x, 2))
ok("3.2 basic for (2t+t^2)(D), n <= 6",
   p[0] == 1 and all(Poly(p[n], x).degree() == n for n in range(1, N + 2))
   and all(p[n].subs(x, 0) == 0 for n in range(1, N + 2))
   and all(expand(fD(p[n + 1]) - (n + 1)*p[n]) == 0 for n in range(N + 1)))
ok("3.2 p1 = x/2", p[1] == x/2)
ok("3.2 p2 = x^2/4 - x/4", expand(p[2] - (x**2/4 - x/4)) == 0)

# 4.1 control: Touchard polynomials are not Sheffer for E - I
T = [sheffer(1, exp(t) - 1, n) for n in range(4)]
ok("4.1 T1 = x, T2 = x^2 + x", T[1] == x and expand(T[2] - (x**2 + x)) == 0)
ok("4.1 (E - I) T2 = 2x + 2 != 2 T1", expand(E(1, T[2]) - T[2]) == 2*x + 2 and 2*T[1] == 2*x)
# no g makes sheffer(g, log(1+t)) equal to T up to n = 2
g0, g1, g2 = symbols('g0 g1 g2')
s1 = sheffer(g0 + g1*t + g2*t**2, log(1 + t), 1)
s2 = sheffer(g0 + g1*t + g2*t**2, log(1 + t), 2)
ok("4.1 s2(g, log(1+t)) has x-coefficient 2 g1 - g0, T forces g0 = 1, g1 = 0, so -1 != 1",
   expand(s1 - (g0*x + g1)) == 0 and Poly(s2, x).coeff_monomial(x) == 2*g1 - g0)

# 4.1 control: Q = D + x D^2
def Q(q):
    return expand(diff(q, x) + x*diff(q, x, 2))
ok("4.1 Q x^k = k^2 x^(k-1), k <= 8", all(expand(Q(x**k) - k**2 * x**(k - 1)) == 0 for k in range(1, 9)) and Q(x**0) == 0)
ok("4.1 indicator of Q is t", [Q(x**k).subs(x, 0) for k in range(8)] == [0, 1, 0, 0, 0, 0, 0, 0])
ok("4.1 Q x^2 = 4x", Q(x**2) == 4*x)
ok("4.1 Q E x^2 = 4x + 2, E Q x^2 = 4x + 4", Q(E(1, x**2)) == 4*x + 2 and E(1, Q(x**2)) == 4*x + 4)

# 6.3 control: Roman's Sheffer sequence for (1, e^t - 1) is (x)_n: gf e^{x fbar}, fbar = log(1+t)
ok("6.3 Roman's sequence for (1, e^t - 1) is (x)_n, n <= 6",
   all(expand(sheffer(1, log(1 + t), n) - ff(x, n)) == 0 for n in range(N + 1)))
ok("6.3 toSheffer (1, e^t - 1) is Touchard, T4", expand(sheffer(1, exp(t) - 1, 4) - (x**4 + 6*x**3 + 7*x**2 + x)) == 0)

# 6.4 control over Q x Q: componentwise. e = (1,0), e' = (0,1); e x^n and e' x^n.
# Appell: degree n (coefficient nonzero) and derivative relation, in each component.
e, e2 = (1, 0), (0, 1)
mul = lambda a, b: (a[0]*b[0], a[1]*b[1])
ok("6.4 e, e' nonzero idempotents with e e' = 0", mul(e, e) == e and mul(e2, e2) == e2 and mul(e, e2) == (0, 0))
ok("6.4 D(c x^(n+1)) = (n+1) c x^n for c = e, e' (componentwise)",
   all(expand(diff(c*x**(n + 1), x) - (n + 1)*c*x**n) == 0 for c in (0, 1) for n in range(N + 1)))
# umbral composition of r_n = e' x^n with s_n = e x^n: x^k -> s_k, so r_n -> e' * e x^n = 0
ok("6.4 composition is e e' x^n = 0", mul(e2, e) == (0, 0))

# 6.4 control over Q[s]: (s x)^n is of binomial type, leading coefficient s^n not a unit
s, y = symbols('s y')
pn = lambda n, z: (s*z)**n
ok("6.4 (s x)^n binomial type, n <= 6",
   all(expand(pn(n, x + y) - sum(binomial(n, k)*pn(k, x)*pn(n - k, y) for k in range(n + 1))) == 0 for n in range(N + 1)))

# 5.3 route: power corollary for 1 <= k <= n and the x^0 coefficient, pi = 2 + t
pi = 2 + t
f = t*pi
fb = series(sqrt(1 + t) - 1, t, 0, N + 3).removeO()   # inverse of 2t + t^2
ok("5.3 n [t^n] fbar^k = k [t^(n-k)] pi^(-n), 1 <= k <= n <= 6",
   all(n*series(fb**k, t, 0, n + 1).removeO().coeff(t, n)
       == k*series(pi**(-n), t, 0, n - k + 1).removeO().coeff(t, n - k)
       for n in range(1, N + 1) for k in range(1, n + 1)))
ok("5.3 p_n(0) = 0 for 1 <= n <= 6", all(p[n].subs(x, 0) == 0 for n in range(1, N + 1)))
print("all passed")
