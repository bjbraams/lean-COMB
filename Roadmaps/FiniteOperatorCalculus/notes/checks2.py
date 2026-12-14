"""Additional Checks of the FiniteOperatorCalculus README (retargeted text).

Exact arithmetic with sympy. Run: python3 -I checks2.py > checks2.out
"""
from sympy import (symbols, Rational, factorial, binomial, exp, log, series, expand, Poly,
                   diff, ff, rf)
from sympy.functions.combinatorial.numbers import stirling

x, y, t, z = symbols('x y t z')
N = 7


def taylor_coeffs(expr, var, n):
    s = series(expr, var, 0, n + 1).removeO()
    return [expand(s.coeff(var, k)) for k in range(n + 1)]


def sheffer(g, phi, n):
    return [expand(factorial(k) * c) for k, c in enumerate(taylor_coeffs(g * exp(x * phi), t, n))]


def exp_riordan(g, f, n, k):
    return Rational(factorial(n), factorial(k)) * taylor_coeffs(g * f**k, t, n)[n]


def ok(name, cond):
    print(f"{'PASS' if cond else 'FAIL'}  {name}")
    assert cond, name


def nok(name, cond):
    print(f"{'PASS' if not cond else 'FAIL'}  (negative) {name}")
    assert not cond, name


# 2.1: first Sheffer polynomials of g = 1/(1-2t), phi = 3t + t^2
g, phi = 1 / (1 - 2 * t), 3 * t + t**2
s = sheffer(g, phi, N)
print("2.1 s_0, s_1, s_2 =", s[0], "|", s[1], "|", s[2])
ok("2.1 s_0 = 1, s_1 = 3x + 2, s_2 = 9x^2 + 14x + 8",
   s[0] == 1 and s[1] == expand(3 * x + 2) and s[2] == expand(9 * x**2 + 14 * x + 8))
ok("2.1 shefferPoly 1 t n = x^n, n <= 7", sheffer(1, t, N) == [x**n for n in range(N + 1)])
nok("2.1 without n!: [t^2] g e^{x phi} equals s_2",
    taylor_coeffs(g * exp(x * phi), t, 2)[2] == s[2])
# 2.2: coefficients are the entries of [g, phi]; degree, leading coefficient, value at 0
ok("2.2 coeff_k s_n = [g, phi]_{n,k}, n <= 6",
   all(Poly(s[n], x).coeff_monomial(x**k) == exp_riordan(g, phi, n, k)
       for n in range(N) for k in range(n + 1)))
ok("2.2 deg s_n = n, leading coefficient 3^n, s_n(0) = n! 2^n",
   all(Poly(s[n], x).degree() == n and Poly(s[n], x).LC() == 3**n
       and s[n].subs(x, 0) == factorial(n) * 2**n for n in range(N)))
s2 = sheffer(1, t**2, 4)
ok("2.2 phi = t^2: s_1 = 0, s_2 = 2x", s2[1] == 0 and s2[2] == 2 * x)
ok("2.2 ordinary array (1, e^t - 1) at (2,1) is 1/2, exponential is 1",
   taylor_coeffs((exp(t) - 1), t, 2)[2] == Rational(1, 2)
   and exp_riordan(1, exp(t) - 1, 2, 1) == 1 and stirling(2, 1) == 1)
ok("2.2 row 4 of [1, e^t - 1] is x^4 + 6x^3 + 7x^2 + x",
   sheffer(1, exp(t) - 1, 4)[4] == expand(x**4 + 6 * x**3 + 7 * x**2 + x))

# 1.2: taylor commutes with derivative
p = 3 * x**4 - x + 2
ok("1.2 D E^a p = E^a D p", expand(diff(p.subs(x, x + z), x)) == expand(diff(p, x).subs(x, x + z)))

# 1.3: vanishing lemma, negative control over Z/2 (no unique division)
ok("1.3 x^2 - x vanishes at 0, 1 but has degree 2 (needs the values 0..deg)",
   all((m**2 - m) == 0 for m in (0, 1)) and (2**2 - 2) != 0)
ok("1.3 over Z/2: x^2 + x vanishes at 0, 1, 2 mod 2", all((m * m + m) % 2 == 0 for m in range(3)))

# 3.4: lowering relations, polynomial form of the difference relations
for n in range(N):
    lhs = expand(ff(x + 1, n + 1) - ff(x, n + 1))
    ok(f"3.4 (E - I)(x)_{n+1} = {n+1} (x)_{n}", lhs == expand((n + 1) * ff(x, n)))
    lhs = expand(rf(x, n + 1) - rf(x - 1, n + 1))
    ok(f"3.4 (I - E^-1) x^({n+1}) = {n+1} x^({n})", lhs == expand((n + 1) * rf(x, n)))
# 3.4: [1, e^t - 1] has entries S(n, k)
ok("3.4 [1, e^t - 1]_{n,k} = S(n,k), n,k <= 7",
   all(exp_riordan(1, exp(t) - 1, n, k) == stirling(n, k) for n in range(N + 1) for k in range(n + 1)))

# 4.1: IsShefferSequence reads Q only through its indicator: N = x D^2 has indicator 0
ok("conventions: x D^2 has indicator 0",
   all(expand(x * diff(x**k, x, 2)).subs(x, 0) == 0 for k in range(N)))
nok("conventions: x D^2 commutes with E^1 on x^2",
    expand((x * diff(x**2, x, 2)).subs(x, x + 1)) == expand(x * diff((x + 1)**2, x, 2)))

# 5.4: Roman (4.1.9) after y -> y + n z is Abel's identity
def abel(n):
    return 1 if n == 0 else expand(x * (x - n * z)**(n - 1))
for n in range(N):
    roman = sum(binomial(n, k) * abel(k) * (y - z * (n - k))**(n - k) for k in range(n + 1))
    ok(f"5.4 Roman (4.1.9), n = {n}", expand(roman - (x + y - n * z)**n) == 0)
    ab = sum(binomial(n, k) * abel(k) * (y + k * z)**(n - k) for k in range(n + 1))
    ok(f"5.4 Abel's identity, n = {n}", expand(ab - (x + y)**n) == 0)
# 5.3: transfer at n = 0
ok("5.3 n = 0: p_1 = x P^{-1} 1 = x/2 for f = 2t + t^2", sheffer(1, (1 + t)**Rational(1, 2) - 1, 1)[1] == x / 2)

# 6.5: instances
for n in range(N):
    ok(f"6.5 x^{n} = sum S(n,k) (x)_k", expand(sum(stirling(n, k) * ff(x, k) for k in range(n + 1)) - x**n) == 0)
print("all checks passed")
