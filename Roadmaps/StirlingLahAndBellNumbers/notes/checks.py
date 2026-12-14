"""Numerical checks for the README of the roadmap StirlingLahAndBellNumbers.

Every number stated in a Check of README.md is recomputed here from the definitions
(recurrences of Mathlib's Stirling and Bell numbers, the recurrence defining Nat.lah, brute-force
counts of permutations, surjections, partitions into linearly ordered blocks and descents, and
exact series arithmetic with sympy). Run: python3 checks.py > checks.out
"""

from itertools import permutations, product
from math import comb, factorial, prod
from fractions import Fraction
import sympy as sp
import mpmath

mpmath.mp.dps = 60
N = 12

# --- definitions by the Mathlib / roadmap recurrences ------------------------------------------
def table(rec):
    t = [[0] * (N + 2) for _ in range(N + 2)]
    t[0][0] = 1
    for n in range(N + 1):
        for k in range(N + 1):
            t[n + 1][k + 1] = rec(t, n, k)
    return t

c = table(lambda t, n, k: n * t[n][k + 1] + t[n][k])           # Nat.stirlingFirst
S = table(lambda t, n, k: (k + 1) * t[n][k + 1] + t[n][k])     # Nat.stirlingSecond
L = table(lambda t, n, k: (n + k + 1) * t[n][k + 1] + t[n][k]) # Nat.lah
def s(n, k):  # signedStirlingFirst
    return (-1) ** (n - k) * c[n][k] if k <= n else 0
bell = [1]
for n in range(N):
    bell.append(sum(comb(n, i) * bell[n - i] for i in range(n + 1)))  # Nat.bell_succ

def out(*a):
    print(*a)

out("== 1.1 signed Stirling numbers")
out("s(3,.)", [s(3, k) for k in range(4)], " s(4,.)", [s(4, k) for k in range(5)])
out("wrong sign (-1)^k [3 1] =", (-1) ** 1 * c[3][1], "vs s(3,1) =", s(3, 1))
out("row sums sum_k s(n,k) n=0..5:", [sum(s(n, k) for k in range(n + 1)) for n in range(6)])
ok = all(s(n + 1, k + 1) == s(n, k) - n * s(n, k + 1) for n in range(10) for k in range(10))
out("recurrence s(n+1,k+1)=s(n,k)-n s(n,k+1) for n,k<10:", ok)

x = sp.symbols('x')
def rising(n):
    return sp.expand(prod([x + i for i in range(n)], start=sp.Integer(1)))
def falling(n):
    return sp.expand(prod([x - i for i in range(n)], start=sp.Integer(1)))

out("== 1.2 coefficients")
out("x^(3 up) =", rising(3), " x^(4 down) =", falling(4))
ok = all(sp.Poly(rising(n), x).coeff_monomial(x ** k) == c[n][k] for n in range(9) for k in range(n + 1))
ok2 = all(sp.Poly(falling(n), x).coeff_monomial(x ** k) == s(n, k) for n in range(9) for k in range(n + 1))
out("coeff rising = [n k], coeff falling = s(n,k), n<9:", ok, ok2)
out("negative control: coeff_1 of x^(3 up) =", sp.Poly(rising(3), x).coeff_monomial(x), "=[3 1]; [3 2] =", c[3][2])

out("== 1.3 powers in falling and rising factorials")
ok = all(sp.expand(x ** n - sum(S[n][k] * falling(k) for k in range(n + 1))) == 0 for n in range(9))
out("x^n = sum S(n,k) x^(k down), n<9:", ok)
out("n=3:", sp.expand(falling(1) + 3 * falling(2) + falling(3)),
    "; with rising factorials at n=2:", sp.expand(S[2][1] * rising(1) + S[2][2] * rising(2)),
    "; n=0 sum over 1<=k<=0:", sum(S[0][k] * falling(k) for k in range(1, 1)))
ok = all(sp.expand(x ** n - sum((-1) ** (n - k) * S[n][k] * rising(k) for k in range(n + 1))) == 0 for n in range(9))
out("x^n = sum (-1)^(n-k) S(n,k) x^(k up), n<9:", ok)
out("n=2:", sp.expand(rising(2) - rising(1)), "; without signs:", sp.expand(rising(2) + rising(1)))

out("== 1.4 orthogonality")
ok = all(sum(S[n][k] * s(k, m) for k in range(n + 1)) == (1 if n == m else 0) for n in range(10) for m in range(10))
ok2 = all(sum(s(n, k) * S[k][m] for k in range(n + 1)) == (1 if n == m else 0) for n in range(10) for m in range(10))
out("both orthogonality relations n,m<10:", ok, ok2)
out("n=3,m=1: sum S(3,k)s(k,1) =", sum(S[3][k] * s(k, 1) for k in range(4)),
    "; unsigned sum S(3,k)[k 1] =", sum(S[3][k] * c[k][1] for k in range(4)))
out("inversion with a = 1: sum_k s(n,k) bell(k), n=0..7:", [sum(s(n, k) * bell[k] for k in range(n + 1)) for n in range(8)])
out("negative: sum_j [3 j] bell(j) =", sum(c[3][j] * bell[j] for j in range(4)))
# coordinates of f = x^2 + 1 in the falling basis: x^2 + 1 = 1 + x + x(x-1)
f = sp.Poly(x ** 2 + 1, x)
coords = [sum(f.coeff_monomial(x ** j) * S[j][m] for j in range(3)) for m in range(3)]
out("coordinates of x^2+1 in falling factorials:", coords,
    sp.expand(sum(coords[m] * falling(m) for m in range(3)) - (x ** 2 + 1)) == 0)

out("== 2.1 binomial recurrences")
ok = all(S[n + 1][m + 1] == sum(comb(n, k) * S[k][m] for k in range(n + 1)) for n in range(10) for m in range(10))
ok2 = all(c[n + 1][m + 1] == sum(c[n][k] * comb(k, m) for k in range(n + 1)) for n in range(10) for m in range(10))
out("(6.15),(6.16) n,m<10:", ok, ok2)
out("S(4,2) =", S[4][2], "= 3+3+1; [4 2] =", c[4][2], "=", sum(c[3][k] * comb(k, 1) for k in range(4)))
out("negative control: sum_k C(3,k) S(k,1) without shift =", sum(comb(3, k) * S[k][1] for k in range(4)), "vs S(3,1) =", S[3][1])

out("== 2.2 special values")
out("S(n+1,2) n=0..6:", [S[n + 1][2] for n in range(7)], "2^n-1:", [2 ** n - 1 for n in range(7)])
H = lambda n: sum(Fraction(1, i + 1) for i in range(n))
out("[n+1 2] n=0..6:", [c[n + 1][2] for n in range(7)], "n! H_n:", [factorial(n) * H(n) for n in range(7)])

out("== 2.3 power sums")
def psum_formula(m, n):
    return sum(Fraction(S[m][j] * sp.ff(n, j + 1), j + 1) for j in range(m + 1))
ok = all(sum(k ** m for k in range(n)) == psum_formula(m, n) for m in range(7) for n in range(9))
out("sum_{k<n} k^m formula m<7,n<9:", ok, " m=2,n=4:", sum(k * k for k in range(4)), psum_formula(2, 4))

out("== 3.1 cycles of permutations")
def cycles(p):
    n = len(p); seen = [False] * n; cnt = 0
    for i in range(n):
        if not seen[i]:
            cnt += 1; j = i
            while not seen[j]:
                seen[j] = True; j = p[j]
    return cnt
def sign(p):
    n = len(p); inv = sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j])
    return (-1) ** inv
for n in range(7):
    cnt = [0] * (n + 1); sgn = [0] * (n + 1); ctype = [0] * (n + 1); ok = True
    for p in permutations(range(n)):
        k = cycles(p); cnt[k] += 1; sgn[k] += sign(p)
        ok = ok and sign(p) == (-1) ** (n - k)
        nontriv = k - sum(1 for i in range(n) if p[i] == i)
        ctype[nontriv] += 1
    out(f"n={n}: counts by cycles {cnt} = [n k] {[c[n][k] for k in range(n+1)]}; signed sums {sgn} = s(n,k) {[s(n,k) for k in range(n+1)]}; sign=(-1)^(n-c): {ok}")
    if n == 3:
        out("   negative control, counts by card cycleType:", ctype)
out("transposition on Fin 3 has cycles:", cycles((1, 0, 2)), "; 3-cycle:", cycles((1, 2, 0)), "; identity:", cycles((0, 1, 2)))
ysym = sp.symbols('y')
out("sum_sigma y^c over S_4 =", sp.expand(sum(ysym ** cycles(p) for p in permutations(range(4)))), "; y^(4 up) =", sp.expand(rising(4).subs(x, ysym)))

out("== 3.2 surjections and the explicit formula")
def surj(n, k):
    return sum(1 for f in product(range(k), repeat=n) if set(f) == set(range(k)))
ok = all(surj(n, k) == factorial(k) * S[n][k] for n in range(6) for k in range(6))
out("#surj(n,k) = k! S(n,k), n,k<6:", ok, " #surj(3,2) =", surj(3, 2), " #surj(0,0) =", surj(0, 0), " #surj(2,0) =", surj(2, 0))
def explicit(n, k, zz=1):
    return sum((-1) ** (k - j) * comb(k, j) * (j ** n if (j, n) != (0, 0) else zz) for j in range(k + 1))
ok = all(explicit(n, k) == factorial(k) * S[n][k] for n in range(10) for k in range(10))
out("k! S(n,k) = sum (-1)^(k-j) C(k,j) j^n, n,k<10:", ok, " n=4,k=2:", explicit(4, 2))
out("negative control 0^0 = 0 at n=k=0:", explicit(0, 0, zz=0), "vs S(0,0) =", S[0][0])

out("== 4.1-4.3 exponential generating functions")
X = sp.symbols('X')
M = 9
def ser(e):
    return sp.series(e, X, 0, M).removeO()
def coeffs(e):
    p = sp.Poly(ser(e), X)
    return [p.coeff_monomial(X ** n) for n in range(M)]
Lg = -sp.log(1 - X)
for k in range(5):
    lhs = [Fraction(factorial(k) * c[n][k], factorial(n)) for n in range(M)]
    rhs = coeffs(Lg ** k) if k > 0 else [1] + [0] * (M - 1)
    lhs2 = [Fraction(factorial(k) * s(n, k), factorial(n)) for n in range(M)]
    rhs2 = coeffs(sp.log(1 + X) ** k) if k > 0 else [1] + [0] * (M - 1)
    out(f"k={k}: k! egf [. k] = (log 1/(1-X))^k: {lhs == rhs}; k! egf s(.,k) = log(1+X)^k: {lhs2 == rhs2}")
out("negative control: [X^2] log(1+X) =", coeffs(sp.log(1 + X))[2], "vs [2 1]/2! =", Fraction(c[2][1], 2))
out("logOf(mk 1) coefficients:", coeffs(Lg))
yv = sp.symbols('y')
biv = coeffs(sp.exp(yv * Lg))
ok = all(sp.simplify(biv[n] * factorial(n) - sum(c[n][k] * yv ** k for k in range(n + 1))) == 0 for n in range(M))
out("bivariate first kind = exp(y log 1/(1-X)):", ok)
for yy in (1, -1, 2):
    out(f"  y={yy}: n!-scaled coefficients", [sp.expand(biv[n] * factorial(n)).subs(yv, yy) for n in range(6)],
        " (1-X)^(-y) coefficients x n!:", [sp.nsimplify(cc * factorial(n)) for n, cc in enumerate(coeffs((1 - X) ** (-yy)))][:6])
biv2 = coeffs(sp.exp(yv * (sp.exp(X) - 1)))
ok = all(sp.simplify(biv2[n] * factorial(n) - sum(S[n][k] * yv ** k for k in range(n + 1))) == 0 for n in range(M))
out("bivariate second kind = exp(y(e^X-1)):", ok)
# column-to-bivariate negative control: L = 1, a(0,k) = 1/k!
out("4.1 negative control (L = 1): sum_k a(0,k) y^k over k<=0 is", 1, "but sum_k y^k/k! = e^y")

out("== 4.4 ordinary generating function")
for k in range(5):
    F = sum(S[n][k] * X ** n for n in range(M))
    lhs = sp.expand(F * prod([1 - j * X for j in range(1, k + 1)], start=sp.Integer(1)))
    lhs = sum(sp.Poly(lhs, X).coeff_monomial(X ** n) * X ** n for n in range(M))
    out(f"k={k}: (sum S(n,k)X^n) prod_(j=1..k)(1-jX) = X^k up to X^{M-1}:", sp.expand(lhs - X ** k) == 0)
F1 = sum(S[n][1] * X ** n for n in range(M))
out("negative control k=1 without the factor (1-X): first coefficients", [S[n][1] for n in range(5)], "is not X")

out("== 4.5 symmetric functions")
def esym(vals, j):
    from itertools import combinations
    return sum(prod(cmb, start=1) for cmb in combinations(vals, j))
def hsym(vals, n):
    from itertools import combinations_with_replacement
    return sum(prod(cmb, start=1) for cmb in combinations_with_replacement(vals, n))
ok = all(c[n][n - j] == esym(list(range(n)), j) for n in range(9) for j in range(n + 1))
ok2 = all(S[n + k][k] == hsym(list(range(1, k + 1)), n) for n in range(8) for k in range(6))
out("[n, n-j] = e_j(0..n-1):", ok, "; S(n+k,k) = h_n(1..k):", ok2)
out("[4 2] = e_2(0,1,2,3) =", esym([0, 1, 2, 3], 2), "; negative e_2(1,2,3,4) =", esym([1, 2, 3, 4], 2),
    "; S(4,2) = h_2(1,2) =", hsym([1, 2], 2))
out("negative control j>n: n=2, k=3: [2 3] =", c[2][3], " but e_0 = 1")

out("== 4.6 Eulerian numbers (CAC 2.18 definition, brute force)")
def descents(p):
    return sum(1 for i in range(len(p) - 1) if p[i + 1] < p[i])
A = {}
for n in range(8):
    row = [0] * (n + 1)
    for p in permutations(range(n)):
        row[descents(p)] += 1
    A[n] = row
    out(f"A({n},.) =", row)
ok = all(factorial(m) * S[n][m] == sum(A[n][k] * comb(k, n - m) for k in range(n + 1)) for n in range(8) for m in range(n + 1))
out("m! S(n,m) = sum_k A(n,k) C(k,n-m), m<=n<8:", ok, " n=3,m=2:", factorial(2) * S[3][2], sum(A[3][k] * comb(k, 1) for k in range(4)))
out("negative control m>n (n=1,m=2): lhs", factorial(2) * S[1][2], " rhs with truncated n-m=0:", sum(A[1][k] * comb(k, 0) for k in range(2)))
for d in range(0, 5):
    F = sum(m ** d * X ** m for m in range(M + 2))  # 0^0 = 1
    lhs = sp.expand((1 - X) ** (d + 1) * F)
    lhs = sum(sp.Poly(lhs, X).coeff_monomial(X ** n) * X ** n for n in range(M))
    rhs = sum(A[d][k] * X ** (k + 1) for k in range(d))
    out(f"d={d}: (1-X)^(d+1) sum m^d X^m = {lhs}  ; sum_(k<d) A(d,k)X^(k+1) = {rhs} ; equal: {sp.expand(lhs-rhs)==0}" + (" (negative control: d = 0 excluded)" if d == 0 else ""))
# Worpitzky as polynomial identity
ok = all(sp.expand(sp.expand_func(x ** n - sum(A[n][k] * sp.binomial(x + k, n) for k in range(n + 1)))) == 0 for n in range(7))
out("Worpitzky x^n = sum A(n,k) C(x+k,n) as polynomials, n<7:", ok)

out("== 5.1 Bell numbers")
out("bell 0..10:", bell[:11])
ok = all(bell[n] == sum(S[n][k] for k in range(n + 1)) for n in range(N))
out("bell(n) = sum_k S(n,k), n<12:", ok, " n=4:", [S[4][k] for k in range(5)])
out("sum_j s(n,j) bell(j) = 1 for n<12:", all(sum(s(n, j) * bell[j] for j in range(n + 1)) == 1 for n in range(N)),
    " n=3:", sum(s(3, j) * bell[j] for j in range(4)))
def setparts(lst):
    if not lst:
        yield []
        return
    first, rest = lst[0], lst[1:]
    for p in setparts(rest):
        yield [[first]] + p
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
out("number of set partitions of Fin n, n<8:", [sum(1 for _ in setparts(list(range(n)))) for n in range(8)])

out("== 5.2 Dobinski")
for n in range(7):
    tot = mpmath.nsum(lambda j: mpmath.mpf(j) ** n / mpmath.factorial(j) if j > 0 else (1 if n == 0 else 0), [0, mpmath.inf])
    out(f"n={n}: sum j^n/j! = {mpmath.nstr(tot, 30)} ; e*bell = {mpmath.nstr(mpmath.e * bell[n], 30)} ; diff {mpmath.nstr(tot - mpmath.e*bell[n], 5)}")
def touch(n, r):
    return sum(S[n][k] * mpmath.mpf(r) ** k for k in range(n + 1))
for (n, r) in [(3, 2), (2, -1), (4, mpmath.mpf('0.5')), (5, -3)]:
    tot = mpmath.nsum(lambda j: mpmath.mpf(j) ** n * mpmath.mpf(r) ** j / mpmath.factorial(j), [0, mpmath.inf])
    out(f"n={n}, r={r}: sum = {mpmath.nstr(tot, 30)} ; e^r T_n(r) = {mpmath.nstr(mpmath.exp(r) * touch(n, r), 30)} ; T_n(r) = {mpmath.nstr(touch(n, r), 20)}")
out("negative control 0^0 = 0 at n = 0: sum_{j>=1} 1/j! =", mpmath.nstr(mpmath.e - 1, 20), "vs e*bell(0) =", mpmath.nstr(mpmath.e, 20))

out("== 5.3 Touchard congruences")
BIG = 80
bellbig = [1]
for n in range(BIG + 300):
    bellbig.append(sum(comb(n, i) * bellbig[n - i] for i in range(n + 1)))
for p in (2, 3, 5, 7, 11):
    ok = all((bellbig[n + p ** m] - m * bellbig[n] - bellbig[n + 1]) % p == 0
             for m in range(0, 4) for n in range(40) if n + p ** m < len(bellbig))
    out(f"p={p}: bell(n+p^m) = m bell(n) + bell(n+1) mod p for m<4, n<40:", ok)
out("p=2: bell2 =", bellbig[2], "; p=3: bell3 mod 3 =", bellbig[3] % 3, "; p=3,m=2: bell9 =", bellbig[9], "mod 3 =", bellbig[9] % 3)
out("negative control (pv+h reading, p=3,v=2,h=0): bell6 mod 3 =", bellbig[6] % 3, "vs (2*bell0+bell1) mod 3 =", (2 + 1) % 3)
out("negative control composite p=4, n=0, m=1: bell4 mod 4 =", bellbig[4] % 4, "vs (bell0+bell1) mod 4 =", 2)

out("== 6.1 Lah numbers")
for n in range(7):
    out(f"L({n},.) =", [L[n][k] for k in range(n + 1)])
ok = all(L[n + 1][k] == (n + k) * L[n][k] + L[n][k - 1] for n in range(10) for k in range(1, 11))
out("L(n+1,k) = (n+k)L(n,k)+L(n,k-1), k>=1:", ok)
ok = all(L[n + 1][k + 1] * factorial(k + 1) == comb(n, k) * factorial(n + 1) for n in range(10) for k in range(10))
out("L(n+1,k+1)(k+1)! = C(n,k)(n+1)!:", ok)
def clah(n, k):  # Complex.lah of SpecialFunctionsGamma 4.3
    if k == 0:
        return 1 if n == 0 else 0
    if n < k:
        return 0
    return Fraction(comb(n - 1, k - 1) * factorial(n), factorial(k))
out("Complex.lah = Nat.lah for n,k<11:", all(clah(n, k) == L[n][k] for n in range(11) for k in range(11)))
out("L(n+1,1) = (n+1)!:", all(L[n + 1][1] == factorial(n + 1) for n in range(10)), "; L(n+1,n) = n(n+1):", all(L[n + 1][n] == n * (n + 1) for n in range(10)))
out("negative control truncated closed form at n=1,k=0: C(0,0)*1!/0! =", comb(0, 0) * 1, "vs L(1,0) =", L[1][0])
out("Comtet's signed L_{n,k} = (-1)^n L(n,k): row 3:", [(-1) ** 3 * L[3][k] for k in range(1, 4)])

out("== 6.2 partitions into linearly ordered blocks (brute force)")
def lah_count(n):
    cnt = [0] * (n + 1)
    for p in setparts(list(range(n))):
        cnt[len(p)] += prod(factorial(len(b)) for b in p)
    return cnt
for n in range(7):
    out(f"n={n}: counts {lah_count(n)} = L(n,.) {[L[n][k] for k in range(n+1)]}; total {sum(lah_count(n))}")
out("negative control n=3,k=2: without orders", S[3][2], "; with orders of blocks too", factorial(2) * L[3][2])

out("== 6.3 inverse relations and Stirling product")
ok = all(sum((-1) ** (n - k) * L[n][k] * L[k][m] for k in range(n + 1)) == (1 if n == m else 0) for n in range(10) for m in range(10))
ok2 = all(sum(L[n][k] * (-1) ** max(k - m, 0) * L[k][m] for k in range(n + 1)) == (1 if n == m else 0) for n in range(10) for m in range(10))
out("sum (-1)^(n-k) L(n,k)L(k,m) = delta:", ok, "; sum L(n,k)(-1)^(k-m) L(k,m) = delta:", ok2)
out("n=2,m=1 terms:", [(-1) ** (2 - k) * L[2][k] * L[k][1] for k in range(3)])
ok3 = all(sum((-1) ** n * L[n][k] * (-1) ** k * L[k][m] for k in range(n + 1)) == (1 if n == m else 0) for n in range(10) for m in range(10))
out("involution ((-1)^n L(n,k))^2 = I:", ok3)
out("negative control: unsigned L*L at n=2,m=1:", sum(L[2][k] * L[k][1] for k in range(3)))
ok = all(L[n][k] == sum(c[n][j] * S[j][k] for j in range(n + 1)) for n in range(10) for k in range(10))
out("L(n,k) = sum_j [n j] S(j,k):", ok)
out("n=5,k=2: c.S =", sum(c[5][j] * S[j][2] for j in range(6)), "; reversed S.c =", sum(S[5][j] * c[j][2] for j in range(6)), "; L(5,2) =", L[5][2])
ok = all(sp.expand(rising(n) - sum(L[n][k] * falling(k) for k in range(n + 1))) == 0 for n in range(8))
ok2 = all(sp.expand(falling(n) - sum((-1) ** (n - k) * L[n][k] * rising(k) for k in range(n + 1))) == 0 for n in range(8))
out("Lah expansions as polynomials n<8:", ok, ok2)

out("== 6.4 Lah exponential generating function")
for k in range(5):
    lhs = [Fraction(factorial(k) * L[n][k], factorial(n)) for n in range(M)]
    rhs = coeffs((X / (1 - X)) ** k) if k > 0 else [1] + [0] * (M - 1)
    out(f"k={k}: k! egf L(.,k) = (X/(1-X))^k:", lhs == rhs)
biv3 = coeffs(sp.exp(yv * X / (1 - X)))
ok = all(sp.simplify(biv3[n] * factorial(n) - sum(L[n][k] * yv ** k for k in range(n + 1))) == 0 for n in range(M))
out("bivariate Lah = exp(y X/(1-X)):", ok)
