"""Numerical and symbolic checks for the README of HypergeometricTermsAndCreativeTelescoping.

Run with `python3 -I checks.py`; the output is saved in checks.out.
All arithmetic is exact (sympy Rationals) unless stated.
"""
import itertools
import random
from fractions import Fraction as Fr
from math import comb, factorial

import sympy as sp

n, k, X = sp.symbols('n k X')


def section(title):
    print('\n== ' + title)


def C(nn, kk):
    """Binomial coefficient C(n, k) for n in N, k in Z, zero outside 0 <= k <= n."""
    if kk < 0 or kk > nn:
        return 0
    return comb(nn, kk)


# ---------------------------------------------------------------- Layer 1
section('1.1 eventually zero sequence: t = indicator of {0}, p = X, q = 0')
t = lambda kk: 1 if kk == 0 else 0
print(all(kk * t(kk + 1) == 0 * t(kk) for kk in range(50)))

section('1.2 k! + 1 is not hypergeometric (argument check: (k+1)!+1 vs (k+1)(k!+1))')
for kk in range(6):
    lhs = factorial(kk + 1) + 1
    rhs = (kk + 1) * (factorial(kk) + 1)
    print(kk, lhs, rhs, rhs - lhs)  # rhs - lhs = k, not eventually 0

section('1.3 C(n, k) in k: (k+1) C(n,k+1) = (n-k) C(n,k) for all k in N, n = 0..6')
print(all((kk + 1) * C(nn, kk + 1) == (nn - kk) * C(nn, kk)
          for nn in range(7) for kk in range(15)))

section('1.3 rising factorial: (a)_{k+1} = (a + k) (a)_k, a = 1/3')
a = sp.Rational(1, 3)
print(all(sp.rf(a, kk + 1) == (a + kk) * sp.rf(a, kk) for kk in range(10)))


def solution_space_dim(p, q, N=40):
    """Dimension of the solutions on [0, N] of p(k) t(k+1) = q(k) t(k), k < N."""
    rows = []
    for kk in range(N):
        row = [0] * (N + 1)
        row[kk + 1] += p.subs(X, kk)
        row[kk] -= q.subs(X, kk)
        rows.append(row)
    M = sp.Matrix(rows)
    return (N + 1) - M.rank()


section('1.4 solution space: p = X, q = 1 (s = 1): dimension 1 < s + 1 = 2')
print(solution_space_dim(X, sp.Integer(1)))
section('1.4 solution space: p = X, q = X (s = 1, q vanishes at the root): dimension 2')
print(solution_space_dim(X, X))
section('1.4 solution space: p = X(X - 2), q = X(X - 2)(X + 5) (s = 2): dimension 3')
print(solution_space_dim(X * (X - 2), X * (X - 2) * (X + 5)))
section('1.4 solution space: p = X(X - 2), q = 1 (s = 2): dimension 1')
print(solution_space_dim(X * (X - 2), sp.Integer(1)))

# ---------------------------------------------------------------- Layer 2
section('2.1 coefficient below the leading one of f(X + r), random tests')
random.seed(1)
ok = True
for _ in range(200):
    d = random.randint(0, 6)
    coeffs = [sp.Rational(random.randint(-5, 5), random.randint(1, 4)) for _ in range(d + 1)]
    if coeffs[-1] == 0:
        coeffs[-1] = 1
    f = sum(c * X ** i for i, c in enumerate(coeffs))
    r = sp.Rational(random.randint(-5, 5), random.randint(1, 3))
    g = sp.Poly(sp.expand(f.subs(X, X + r)), X)
    fd = sp.Poly(f, X)
    dd = fd.degree()
    lhs = g.coeff_monomial(X ** max(dd - 1, 0))
    rhs = fd.coeff_monomial(X ** max(dd - 1, 0)) + dd * r * fd.LC()
    ok &= (lhs == rhs)
print(ok)

section('2.1 shifts: X and (X - 3)(X + h) share a factor exactly for h = 3 (h <= 50)')
print([h for h in range(51) if sp.gcd(X, (X - 3).subs(X, X + h)) != 1])
section('2.1 negative control in characteristic 5: X and X + h share a factor for h = 0 mod 5')
print([h for h in range(21) if sp.Poly(X + h, X, modulus=5).gcd(sp.Poly(X, X, modulus=5)).degree() > 0])


def is_gosper_form(p, q, a, b, c, H=60):
    ratio = sp.simplify(q * b * c - p * a * c.subs(X, X + 1)) == 0
    cop = all(sp.gcd(a, b.subs(X, X + h)) == 1 for h in range(H))
    return ratio and cop and c != 0


section('2.2 PWZ Example 5.3.2: r = (n+3)/(n(n+1)), GP form a = 1, b = n, c = (n+1)(n+2)')
p, q = X * (X + 1), X + 3
a, b, c = sp.Integer(1), X, (X + 1) * (X + 2)
print('Gosper form:', is_gosper_form(p, q, a, b, c))
print('gcd(a, c) = 1:', sp.gcd(a, c) == 1, ' gcd(b, c(X+1)) = 1:', sp.gcd(b, c.subs(X, X + 1)) == 1)
kk_ = 4
A, B, Cc = X - kk_, X * (X - kk_ + 1), (X + 1) * (X + 2) * (X - kk_)
print('alternative (k = 4) is a Gosper form:', is_gosper_form(p, q, A, B, Cc),
      ' gcd(A, C) =', sp.gcd(A, Cc), ' c | C:', sp.rem(Cc, c, X) == 0)

# ---------------------------------------------------------------- Layer 3


def gosper_op(a, b, x):
    return sp.expand(a * x.subs(X, X + 1) - b.subs(X, X - 1) * x)


def solve_gosper(a, b, c, D):
    cs = sp.symbols('x0:%d' % (D + 1))
    x = sum(cs[i] * X ** i for i in range(D + 1))
    eqs = sp.Poly(gosper_op(a, b, x) - c, X).all_coeffs()
    sol = sp.solve(eqs, cs, dict=True)
    if not sol:
        return None
    return sp.expand(x.subs(sol[0]).subs({ci: 0 for ci in cs}))


def degree_bound(a, b, c):
    pa = sp.Poly(a, X)
    dA = pa.degree()
    A_ = pa.coeff_monomial(X ** max(dA - 1, 0)) if dA >= 1 else pa.coeff_monomial(1)
    pb1 = sp.Poly(sp.expand(b.subs(X, X - 1)), X)
    B_ = pb1.coeff_monomial(X ** max(dA - 1, 0))
    d0 = (B_ - A_) / pa.LC()
    d0n = int(d0) if d0.is_integer and d0 >= 0 else 0
    return max(sp.Poly(c, X).degree() + 1, d0n)


section('3.4 PWZ Example 5.5.1: t = k!, a = X + 1, b = c = 1: no polynomial solution')
a, b, c = X + 1, sp.Integer(1), sp.Integer(1)
D = degree_bound(a, b, c)
print('bound', D, 'solution', solve_gosper(a, b, c, D))

section('3.4 PWZ Example 5.5.2: t = k k!, a = X + 1, b = 1, c = X: x = 1, z = k!')
a, b, c = X + 1, sp.Integer(1), X
D = degree_bound(a, b, c)
x = solve_gosper(a, b, c, D)
print('bound', D, 'solution', x)
tt = lambda kk: kk * factorial(kk)
z = lambda kk: sp.Integer(1) * factorial(kk)  # b(k-1) x(k) t(k) / c(k) = k k!/k
print(all(z(kk + 1) - z(kk) == tt(kk) for kk in range(12)))
print('sum_{k<6} k k! =', sum(tt(kk) for kk in range(6)), ' 6! - 1 =', factorial(6) - 1)

section('3.4 PWZ Example 5.2.1: t = (4k+1) k!/(2k+1)!, a = 1, b = 2(2X+3), c = 4X+1')
a, b, c = sp.Integer(1), 2 * (2 * X + 3), 4 * X + 1
D = degree_bound(a, b, c)
x = solve_gosper(a, b, c, D)
print('bound', D, 'solution', x)
tq = lambda kk: sp.Rational((4 * kk + 1) * factorial(kk), factorial(2 * kk + 1))
p_, q_ = 2 * (4 * X + 1) * (2 * X + 3), 4 * X + 5  # t(k+1)/t(k) = q/p
print('ratio relation:', all(p_.subs(X, kk) * tq(kk + 1) == q_.subs(X, kk) * tq(kk)
                             for kk in range(10)))
print('Gosper form of q/p:', is_gosper_form(p_, q_, a, b, c))
if x is not None:
    zq = lambda kk: b.subs(X, kk - 1) * x.subs(X, kk) * tq(kk) / c.subs(X, kk)
    print('z(k+1) - z(k) = t(k), k < 12:', all(sp.simplify(zq(kk + 1) - zq(kk) - tq(kk)) == 0
                                             for kk in range(12)))
    print('z(k) for k = 0..3:', [zq(kk) for kk in range(4)])

section('3.4 Kauers-Paule p. 102: t = (-1)^k C(1/2, k): a = X - 1/2, b = X + 1, c = 1')
al = sp.Rational(1, 2)
a, b, c = X - al, X + 1, sp.Integer(1)
D = degree_bound(a, b, c)
x = solve_gosper(a, b, c, D)
print('bound', D, 'solution', x)
tk = lambda kk: (-1) ** kk * sp.binomial(al, kk)
zk = lambda kk: b.subs(X, kk - 1) * x.subs(X, kk) * tk(kk) / c.subs(X, kk)
print(all(sp.simplify(zk(kk + 1) - zk(kk) - tk(kk)) == 0 for kk in range(12)))
print('sum_{k<5} t =', sum(tk(kk) for kk in range(5)), ' z(5) - z(0) =', zk(5) - zk(0),
      ' (-1)^4 C(-1/2, 4) =', sp.binomial(al - 1, 4))

section('3.2 negative control: t = indicator {0}, z = indicator {k >= 1} (hypergeometric:'
        ' p = X, q = X)')
tI = lambda kk: 1 if kk == 0 else 0
zI = lambda kk: 1 if kk >= 1 else 0
print('Delta z = t:', all(zI(kk + 1) - zI(kk) == tI(kk) for kk in range(30)))
print('k z(k+1) = k z(k):', all(kk * zI(kk + 1) == kk * zI(kk) for kk in range(30)))
print('v(k) z(k) = u(k) t(k) forces v(k) = 0 for k >= 1: z(k) =', [zI(kk) for kk in range(5)],
      't(k) =', [tI(kk) for kk in range(5)])

section('3.5 degree cases, random tests (x nonzero)')
random.seed(7)
bad = 0
tests = 0
for _ in range(400):
    da = random.randint(0, 3)
    same = random.random() < 0.6
    db = da if same else random.randint(0, 3)
    lam = sp.Rational(random.randint(1, 3), random.randint(1, 2))
    a = lam * X ** da + sum(sp.Rational(random.randint(-3, 3)) * X ** i for i in range(da))
    lb = lam if (same and random.random() < 0.7) else sp.Rational(random.randint(1, 4))
    b = lb * X ** db + sum(sp.Rational(random.randint(-3, 3)) * X ** i for i in range(db))
    if random.random() < 0.3 and da == db and lb == lam:
        # force second-highest cancellation for some degree d: choose b so that B - A = d lam
        d_target = random.randint(0, 3)
        pa = sp.Poly(a, X)
        A_ = pa.coeff_monomial(X ** (da - 1)) if da >= 1 else pa.coeff_monomial(1)
        # b(X - 1) has coefficient of X^{da-1}: coeff_b(da-1) - da*lam
        if da >= 1:
            target_B = A_ + d_target * lam
            cb = target_B + da * lam
            b = sp.expand(lam * X ** da + cb * X ** (da - 1) +
                          sum(sp.Rational(random.randint(-3, 3)) * X ** i for i in range(da - 1)))
    dx = random.randint(0, 4)
    x = sum(sp.Rational(random.randint(-3, 3)) * X ** i for i in range(dx)) + \
        sp.Rational(random.choice([1, 2, -1])) * X ** dx
    c = gosper_op(a, b, x)
    pa, pb, pc, px = (sp.Poly(e, X) for e in (a, b, c, x))
    degc = pc.degree() if c != 0 else 0
    dA = pa.degree()
    tests += 1
    if pa.degree() != pb.degree() or pa.LC() != pb.LC():
        ok = (c != 0) and px.degree() + max(pa.degree(), pb.degree()) == degc
    else:
        A_ = pa.coeff_monomial(X ** (dA - 1)) if dA >= 1 else pa.coeff_monomial(1)
        B_ = sp.Poly(sp.expand(b.subs(X, X - 1)), X).coeff_monomial(X ** (dA - 1) if dA >= 1 else 1)
        ok = (px.degree() + dA == degc + 1 and c != 0) or (px.degree() * pa.LC() == B_ - A_)
    # degree bound
    if a != 0:
        ok &= px.degree() <= degree_bound(a, b, c)
    if not ok:
        bad += 1
        print('FAIL', a, b, x, c)
print('tests', tests, 'failures', bad)

section('3.5 PWZ Example 5.4.1: a = X, b = X + 2, c = 1: x = C X - 1, kernel = span{X}')
a, b, c = X, X + 2, sp.Integer(1)
print('bound', degree_bound(a, b, c))
cs = sp.symbols('y0:3')
xx = cs[0] + cs[1] * X + cs[2] * X ** 2
print(sp.solve(sp.Poly(gosper_op(a, b, xx) - c, X).all_coeffs(), cs, dict=True))
print(sp.solve(sp.Poly(gosper_op(a, b, xx), X).all_coeffs(), cs, dict=True))

section('3.5 kernel of gosperOp 1 1 (x(X+1) - x): constants, dimension 1')
print(sp.solve(sp.Poly(gosper_op(sp.Integer(1), sp.Integer(1), xx), X).all_coeffs(), cs, dict=True))

# ---------------------------------------------------------------- Layer 4
section('4.2 shift relations of F(n, k) = C(n, k) on N x Z (n <= 8, -4 <= k <= 12)')
print(all((nn - kk + 1) * C(nn + 1, kk) == (nn + 1) * C(nn, kk) and
          (kk + 1) * C(nn, kk + 1) == (nn - kk) * C(nn, kk)
          for nn in range(9) for kk in range(-4, 13)))
u = (n + 1) / (n - k + 1)
v = (n - k) / (k + 1)
print('compatibility u(n,k+1) v(n,k) = v(n+1,k) u(n,k):',
      sp.simplify(u.subs(k, k + 1) * v - v.subs(n, n + 1) * u) == 0)

section('4.3 shift ratios of the proper data of C(n, k): P = 1, num (1,0,0), den (0,1,0),(1,-1,0)')


def factorial_ratio(l, d):
    if d >= 0:
        return sp.rf(l + 1, d)
    return 1 / sp.rf(l + d + 1, -d)


def shift_ratio(s, t_):
    num = factorial_ratio(n, s)
    den = factorial_ratio(k, t_) * factorial_ratio(n - k, s - t_)
    return sp.simplify(num / den)


print('rho(1,0) =', sp.factor(shift_ratio(1, 0)), ' rho(0,1) =', sp.factor(shift_ratio(0, 1)))
print('cocycle rho(2,1) = rho(1,1)(n+1,k) rho(1,0):',
      sp.simplify(shift_ratio(2, 1) - shift_ratio(1, 1).subs(n, n + 1) * shift_ratio(1, 0)) == 0)
print('factorialRatio(l, 2 + (-3)) = fR(l, 2) fR(l + 2, -3):',
      sp.simplify(factorial_ratio(n, -1) - factorial_ratio(n, 2) * factorial_ratio(n + 2, -3)) == 0)
print('negative control, d = -1: (l - 1)!/l! = 1/l, fR(l, -1) =', sp.simplify(factorial_ratio(n, -1)))

# ---------------------------------------------------------------- Layer 5
section('5.1 Pascal: C(n+1,k+1) - C(n,k+1) - C(n,k) = 0 on N x Z')
print(all(C(nn + 1, kk + 1) - C(nn, kk + 1) - C(nn, kk) == 0
          for nn in range(10) for kk in range(-4, 14)))
print('weights of the binomial data: alpha = 2, beta = 2, I = 5, J = 0 + 2*2*5 = 20')

section('5.4 binomial: 2 C(n,k) - C(n+1,k) = G(n,k+1) - G(n,k), G(n,k) = C(n,k-1), on N x Z')
print(all(2 * C(nn, kk) - C(nn + 1, kk) == C(nn, kk) - C(nn, kk - 1)
          for nn in range(10) for kk in range(-4, 14)))
R = k / (n - k + 1)
print('rational identity 2 - u = R(n,k+1) v - R:', sp.simplify(2 - u - (R.subs(k, k + 1) * v - R)) == 0)


def G_junk(nn, kk):
    V = nn - kk + 1
    U = kk
    return Fr(0) if V == 0 else Fr(U, V) * C(nn, kk)


fails = [(nn, kk) for nn in range(8) for kk in range(-3, 12)
         if 2 * C(nn, kk) - C(nn + 1, kk) != G_junk(nn, kk + 1) - G_junk(nn, kk)]
print('negative control, G = U F / V with x/0 = 0 fails exactly at', fails)
print('sum recurrence: 2 f(n) - f(n+1) = 0 with f = 2^n:',
      all(2 * 2 ** nn - 2 ** (nn + 1) == 0 for nn in range(10)))

section('5.4 Vandermonde: (n+1) F(n+1,k) - 2(2n+1) F(n,k) = G(n,k+1) - G(n,k), F = C(n,k)^2')
for sign in (1, -1):
    Gv = lambda nn, kk: sign * (3 * nn - 2 * kk + 3) * C(nn, kk - 1) ** 2
    good = all((nn + 1) * C(nn + 1, kk) ** 2 - 2 * (2 * nn + 1) * C(nn, kk) ** 2 ==
               Gv(nn, kk + 1) - Gv(nn, kk) for nn in range(10) for kk in range(-3, 14))
    print('G = %+d (3n - 2k + 3) C(n, k-1)^2:' % sign, good)
print('f(n) = C(2n, n): (n+1) f(n+1) = 2(2n+1) f(n):',
      all((nn + 1) * comb(2 * nn + 2, nn + 1) == 2 * (2 * nn + 1) * comb(2 * nn, nn) for nn in range(12)),
      ' sum_k C(n,k)^2 = C(2n,n):', all(sum(C(nn, j) ** 2 for j in range(nn + 1)) == comb(2 * nn, nn)
                                         for nn in range(12)))

section('5.5 Franel numbers f(n) = sum_k C(n,k)^3: (n+2)^2 f(n+2) = (7n^2+21n+16) f(n+1) + 8(n+1)^2 f(n)')
fr = [sum(C(nn, j) ** 3 for j in range(nn + 1)) for nn in range(15)]
print(fr[:6], all((nn + 2) ** 2 * fr[nn + 2] == (7 * nn ** 2 + 21 * nn + 16) * fr[nn + 1] +
                  8 * (nn + 1) ** 2 * fr[nn] for nn in range(13)))

# ---------------------------------------------------------------- Layer 6
section('6.1 PWZ Example 7.1.1: F = C(n,k)^2 / C(2n,n), R = k^2 (3n-2k+3) / (2(2n+1)(n-k+1)^2)')
for sign in (1, -1):
    def Fw(nn, kk):
        return Fr(C(nn, kk) ** 2, comb(2 * nn, nn))

    def Gw(nn, kk):
        # R F = sign (3n - 2k + 3) C(n, k-1)^2 / (2 (2n+1) C(2n, n)), using k C(n,k) = (n-k+1) C(n,k-1)
        return Fr(sign * (3 * nn - 2 * kk + 3) * C(nn, kk - 1) ** 2, 2 * (2 * nn + 1) * comb(2 * nn, nn))
    good = all(Fw(nn + 1, kk) - Fw(nn, kk) == Gw(nn, kk + 1) - Gw(nn, kk)
               for nn in range(10) for kk in range(-3, 14))
    print('sign %+d: WZ equation holds:' % sign, good)
    if good:
        Fgood, Ggood = Fw, Gw
print('sum_k F(n, k) for n = 0..5:', [sum(Fgood(nn, j) for j in range(nn + 1)) for nn in range(6)])

section('6.3 companion identity for Example 7.1.1: f_k = 0, F(0, j) = [j = 0]')
import mpmath as mp
mp.mp.dps = 50
for kk in range(-1, 5):
    s = mp.nsum(lambda nn: mp.mpf(Ggood(int(nn), kk).numerator) / Ggood(int(nn), kk).denominator
                if Ggood(int(nn), kk) != 0 else 0, [0, mp.inf]) if kk >= 1 else 0
    rhs = -1 if kk >= 1 else 0
    print('k =', kk, ' sum_n G(n,k) =', mp.nstr(s, 30), ' rhs =', rhs)

section('6.2 one-sided form: F(n,k) = C(n,k)/2^n, G(n,k) = -C(n,k-1)/2^(n+1) on N x N')
F1 = lambda nn, kk: Fr(C(nn, kk), 2 ** nn)
G1 = lambda nn, kk: Fr(-C(nn, kk - 1), 2 ** (nn + 1))
print(all(F1(nn + 1, kk) - F1(nn, kk) == G1(nn, kk + 1) - G1(nn, kk) for nn in range(10) for kk in range(15)),
      'G(n,0) =', [G1(nn, 0) for nn in range(3)], ' S(n) =', [sum(F1(nn, j) for j in range(nn + 1)) for nn in range(4)])
F2 = lambda nn, kk: F1(nn, kk + 1)
G2 = lambda nn, kk: G1(nn, kk + 1)
S2 = [sum(F2(nn, j) for j in range(nn + 1)) for nn in range(6)]
print('shifted pair: S(n) =', S2, ' S(n+1) - S(n) =', [S2[i + 1] - S2[i] for i in range(5)],
      ' -G(n, 0) =', [-G2(i, 0) for i in range(5)])

# ---------------------------------------------------------------- Additional controls
section('1.1 negative control: t(k) = k over GF(5)')
print('relation k t(k+1) = (k+1) t(k) mod 5:',
      all((kk * (kk + 1) - (kk + 1) * kk) % 5 == 0 for kk in range(100)),
      ' zeros among k < 30:', [kk for kk in range(30) if kk % 5 == 0])

section('1.2: k! + 1 is not hypergeometric (no p, q of degree <= 3 fit 40 values)')
cs = sp.symbols('c0:8')
pp = sum(cs[i] * X**i for i in range(4)); qq = sum(cs[4 + i] * X**i for i in range(4))
eqs = [pp.subs(X, kk) * (factorial(kk + 1) + 1) - qq.subs(X, kk) * (factorial(kk) + 1)
       for kk in range(40)]
print(sp.solve(eqs, cs, dict=True))

section('1.2 negative control: s = 1_{0}, t = 1')
print('s + t is hypergeometric with p = q = X:',
      all(kk * (1 + (kk + 1 == 0)) == kk * (1 + (kk == 0)) for kk in range(30)))
print('P(k) s(k) = Q(k) t(k) for all k gives Q(k) = 0 for k >= 1, so Q = 0 (s(k) = 0 there)')

section('3.4 negative control: t(k) = k - 5, c = X - 5')
xk = lambda k: k * (k - 1) / sp.Integer(2) - 5 * k
print('gosperOp 1 1 x = X - 5:', sp.expand(xk(X + 1) - xk(X) - (X - 5)) == 0)
zj = lambda k: 0 if k == 5 else xk(k) * (k - 5) / sp.Integer(k - 5)
print([(kk, zj(kk + 1) - zj(kk), kk - 5) for kk in range(3, 7)])

section('4.3: factorialRatio sign convention')
l = sp.symbols('l')
print('(l-1)!/l! =', sp.simplify(sp.gamma(l) / sp.gamma(l + 1)))

# ---------------------------------------------------------------- Pre-review round 1
section('3.4 negative control for infinitely many nonzero t: t = 1_{0}')
tI0 = lambda k: 1 if k == 0 else 0
print('relation k t(k+1) = k(k+1) t(k):', all(kk * tI0(kk + 1) == kk * (kk + 1) * tI0(kk)
                                               for kk in range(30)))
print('Gosper form (X+1, 1, 1) of q/p = X + 1:', is_gosper_form(X, X * (X + 1), X + 1,
                                                                sp.Integer(1), sp.Integer(1)))
print('bound', degree_bound(X + 1, sp.Integer(1), sp.Integer(1)), 'solution',
      solve_gosper(X + 1, sp.Integer(1), sp.Integer(1), degree_bound(X + 1, sp.Integer(1),
                                                                     sp.Integer(1))))
section('3.4 soundness at k = 4 (only c(k+1) = 0 fails)')
print('p(4), c(4), c(5) =', 4 - 5, 4 - 5, 5 - 5, ' z(5) - z(4) =', zj(5) - zj(4), ' t(4) =', -1)

section('3.1: 1/(k+1) is not Gosper-summable')
p_, q_ = X + 2, X + 1   # (k+2) t(k+1) = (k+1) t(k)
print('Gosper form (X+1, X+2, 1):', is_gosper_form(p_, q_, X + 1, X + 2, sp.Integer(1)))
D = degree_bound(X + 1, X + 2, sp.Integer(1))
print('bound', D, 'solution', solve_gosper(X + 1, X + 2, sp.Integer(1), D))

section('4.1: shifts, polyN, evalNK')
n_, k_ = sp.symbols('n k')
sh = lambda R, s, t: R.subs({n_: n_ + s, k_: k_ + t}, simultaneous=True)
print('shift 1 0 (n/k) =', sh(n_ / k_, 1, 0), ' shift 0 0 (n/k) =', sh(n_ / k_, 0, 0))
print('shift 0 1 (n/k) = n/k ?', sp.simplify(sh(n_ / k_, 0, 1) - n_ / k_) == 0,
      ' shift 0 1 (n^2+1) = n^2+1 ?', sh(n_**2 + 1, 0, 1) == n_**2 + 1)
print('shift 1 2 (shift 3 -1 R) = shift 4 1 R for R = n k/(n+k):',
      sp.simplify(sh(sh(n_ * k_ / (n_ + k_), 3, -1), 1, 2) - sh(n_ * k_ / (n_ + k_), 4, 1)) == 0)
print('evalNK 2 (-1) (n k + 1) =', (n_ * k_ + 1).subs({n_: 2, k_: -1}))

section('4.2: F = 0 has every pair of shift quotients (control for compat density)')
u_, v_ = k_, sp.Integer(1)
print('compat for u = k, v = 1 (fails, though F = 0 has these shift quotients):', sp.simplify(sh(u_, 0, 1) * v_ - sh(v_, 1, 0) * u_) == 0)

section('4.3: factorialRatio, nWeight, kWeight, base z = 0')
def fr(l, d):
    return sp.rf(l + 1, d) if d >= 0 else 1 / sp.rf(l + d + 1, -d)
l = sp.symbols('l')
print('factorialRatio l 2 =', sp.factor(fr(l, 2)), ' factorialRatio l (-1) =', fr(l, -1))
print('cocycle fr(l, 3) = fr(l, -2) fr(l - 2, 5):', sp.simplify(fr(l, 3) - fr(l, -2) * fr(l - 2, 5)) == 0)
print('integer l = -1: factorialRatio (-1) 1 =', fr(sp.Integer(-1), 1))
num, den = [(1, 0, 0)], [(0, 1, 0), (1, -1, 0)]
print('binomial nWeight, kWeight =', sum(abs(a) for a, b, c in num + den),
      sum(abs(b) for a, b, c in num + den))
print('P = 1, no factorials, z = 0: rho(0, 1) = P(n, k+1)/P(n, k) * z =', 1 * 0)

section('6.1: WZ pairs on N x Z')
Cz = lambda nn, kk: C(nn, kk) if 0 <= kk <= nn else 0
F3 = lambda nn, kk: sp.Rational(Cz(nn, kk), 2**nn)
G3 = lambda nn, kk: -sp.Rational(Cz(nn, kk - 1), 2**(nn + 1))
print('(C(n,k)/2^n, -C(n,k-1)/2^(n+1)) is a WZ pair:',
      all(F3(nn + 1, kk) - F3(nn, kk) == G3(nn, kk + 1) - G3(nn, kk)
          for nn in range(10) for kk in range(-3, 14)))
print('(C(n,k), C(n,k-1)) is not:',
      not all(Cz(nn + 1, kk) - Cz(nn, kk) == Cz(nn, kk) - Cz(nn, kk - 1)
              for nn in range(10) for kk in range(-3, 14)))

section('5.1 negative control: signed k-weights would give J = 0, but rho(0, i), i <= 5, are independent')
rhos = [sp.ff(n_ - k_, i) / sp.rf(k_ + 1, i) for i in range(6)]
den_ = sp.prod([k_ + j for j in range(1, 6)])
nums = [sp.Poly(sp.cancel(r * den_), k_) for r in rhos]
M = sp.Matrix([[pl.coeff_monomial(k_**d) for d in range(8)] for pl in nums])
print('rank over Q(n) of the numerators (6 = independent):', M.rank(simplify=True))
