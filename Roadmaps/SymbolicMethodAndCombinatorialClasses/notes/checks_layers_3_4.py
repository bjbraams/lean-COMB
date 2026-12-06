"""Checks for Layers 3 and 4 (unlabelled and labelled classes).

Counts of the constructions are computed by brute-force enumeration of the objects of the
definitions in Suggested.lean (lists, multisets, finite sets, unordered pairs, cycles up to
rotation; surjections, set partitions, cyclic orders of blocks), and compared with the
generating-function formulas. Run: python3 checks_layers_3_4.py
"""
from fractions import Fraction as Fr
from itertools import product, combinations_with_replacement, combinations, permutations
from math import comb, factorial, gcd
import sympy as sp

x = sp.symbols('x')
N = 9


def totient(n):
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0] if n > 0 else []


def series_coeffs(expr, n=N):
    s = sp.series(expr, x, 0, n).removeO()
    return [sp.nsimplify(s.coeff(x, k)) for k in range(n)]


def dilation_sum(w, f):
    """coefficients of dilationSum w f, f given by its coefficient list"""
    return [sum(w(k) * f[n // k] for k in divisors(n)) for n in range(len(f))]


print("== dilationSum ==")
X1 = [0, 1] + [0] * (N - 2)
print("w = 1, f = X:", dilation_sum(lambda k: 1, X1))
print("w = 1/k, f = X:", [str(c) for c in dilation_sum(lambda k: Fr(1, k), X1)])
print("w = 1, f = 1 (constant term ignored):", dilation_sum(lambda k: 1, [1] + [0] * (N - 1)))
print("w = 1, f = X^2:", dilation_sum(lambda k: 1, [0, 0, 1] + [0] * (N - 3)))


def exp_series(c):
    """exp of a series with c[0] = 0, coefficients as Fractions"""
    n = len(c)
    e = [Fr(0)] * n
    e[0] = Fr(1)
    # e' = c' e
    for m in range(1, n):
        e[m] = sum(Fr(k) * c[k] * e[m - k] for k in range(1, m + 1)) / m
    return e


def polya(f):
    return dilation_sum(lambda k: Fr(1, k), [Fr(v) for v in f])


def signed_polya(f):
    return dilation_sum(lambda k: Fr((-1) ** (k + 1), k), [Fr(v) for v in f])


print("== polyaExponent / signedPolyaExponent ==")
print("exp(polyaExponent X):", exp_series(polya(X1)))
print("exp(polyaExponent 2X):", exp_series(polya([0, 2] + [0] * (N - 2))))
print("negative control exp(2X) coefficients:", [str(c) for c in exp_series([Fr(0), Fr(2)] + [Fr(0)] * (N - 2))])
print("exp(signedPolyaExponent X):", exp_series(signed_polya(X1)))
print("exp(signedPolyaExponent 2X):", exp_series(signed_polya([0, 2] + [0] * (N - 2))))
print("negative control exp(polyaExponent X) (unsigned) at PSET:", exp_series(polya(X1))[:4])

# ---------- unlabelled classes: brute force ----------
# A class is given by a finite list of (name, size) for sizes < N.


def count(cls, n):
    return sum(1 for (_, s) in cls if s == n)


def counts(cls):
    return [count(cls, n) for n in range(N)]


atom = [("z", 1)]
two_atoms = [("a", 1), ("b", 1)]
posint = [(f"i{k}", k) for k in range(1, N)]  # one object of each size >= 1

print("== atom ==")
print("atom counts:", counts(atom))
print("atom ogf coefficient 0:", count(atom, 0), " (a size-0 atom would be the neutral class)")

print("== sum and prod ==")
s = atom + two_atoms
print("sum(atom, two_atoms) counts:", counts(s))
p = [((a, b), sa + sb) for (a, sa) in two_atoms for (b, sb) in posint if sa + sb < N]
print("prod(two_atoms, posint) counts:", counts(p))
print("ogf product 2x * x/(1-x):", series_coeffs(2 * x * x / (1 - x)))


def seq(cls, maxn=N):
    out = []
    frontier = [((), 0)]
    out.append(((), 0))
    while frontier:
        new = []
        for (l, sz) in frontier:
            for (a, sa) in cls:
                if sa == 0:
                    raise ValueError("size-0 object: infinitely many sequences of size 0")
                if sz + sa < maxn:
                    new.append((l + (a,), sz + sa))
        out += new
        frontier = new
    return out


print("== seq ==")
print("seq(atom):", counts(seq(atom)))
print("seq(two_atoms):", counts(seq(two_atoms)))
print("seq(posint) (compositions):", counts(seq(posint)))
print("1/(1 - x/(1-x)):", series_coeffs(1 / (1 - x / (1 - x))))
try:
    seq([("e", 0)])
except ValueError as e:
    print("negative control seq of a size-0 object:", e)


def msets(cls, maxn=N):
    out = []
    objs = [o for o in cls if o[1] < maxn]
    for r in range(0, maxn):
        for c in combinations_with_replacement(range(len(objs)), r):
            sz = sum(objs[i][1] for i in c)
            if sz < maxn:
                out.append((c, sz))
    return out


def psets(cls, maxn=N):
    out = []
    objs = [o for o in cls if o[1] < maxn]
    for r in range(0, len(objs) + 1):
        for c in combinations(range(len(objs)), r):
            sz = sum(objs[i][1] for i in c)
            if sz < maxn:
                out.append((c, sz))
    return out


print("== mset / pset ==")
print("mset(posint) (partitions):", counts(msets(posint)))
print("exp(polyaExponent(x/(1-x))):", exp_series(polya([0] + [1] * (N - 1))))
prodform = sp.prod([(1 - x**k) ** -1 for k in range(1, N)])
print("prod (1-x^k)^{-1}:", series_coeffs(prodform))
print("mset(two_atoms):", counts(msets(two_atoms)))
print("pset(posint) (distinct parts):", counts(psets(posint)))
print("exp(signedPolyaExponent(x/(1-x))):", exp_series(signed_polya([0] + [1] * (N - 1))))
print("prod (1+x^k):", series_coeffs(sp.prod([(1 + x**k) for k in range(1, N)])))
print("pset(two_atoms):", counts(psets(two_atoms)))
print("negative control: mset(posint) vs pset(posint) at 4:", count(msets(posint), 4),
      count(psets(posint), 4))


def sym2(cls, maxn=N):
    objs = [o for o in cls if o[1] < maxn]
    out = []
    for i in range(len(objs)):
        for j in range(i, len(objs)):
            sz = objs[i][1] + objs[j][1]
            if sz < maxn:
                out.append(((i, j), sz))
    return out


print("== sym2 ==")
print("sym2(atom):", counts(sym2(atom)))
print("sym2(two_atoms):", counts(sym2(two_atoms)), " ordered pairs at 2:", 4,
      " pairs of distinct objects at 2:", 1)
print("sym2(posint):", counts(sym2(posint)))
A = [0] + [1] * (N - 1)
A2 = [sum(A[k] * A[n - k] for k in range(n + 1)) for n in range(N)]
Ax2 = [A[n // 2] if n % 2 == 0 else 0 for n in range(N)]
print("(A^2 + A(x^2))/2 for posint:", [(A2[n] + Ax2[n]) // 2 for n in range(N)])


def cycles(cls, maxn=N):
    """nonempty sequences up to rotation"""
    seen = set()
    out = []
    for (l, sz) in seq(cls, maxn):
        if not l:
            continue
        rots = [l[i:] + l[:i] for i in range(len(l))]
        key = min(rots)
        if key not in seen:
            seen.add(key)
            out.append((key, sz))
    return out


print("== cyc and necklaces ==")
print("cyc(atom):", counts(cycles(atom)))
print("cyc(two_atoms) (binary necklaces):", counts(cycles(two_atoms)))
L = [Fr(0)] + [Fr(1, m) for m in range(1, N)]  # -log(1 - x) for A = x


def neg_log_one_sub(a):
    """coefficients of -logOf(1 - A) = sum A^k / k, A with a[0] = 0"""
    res = [Fr(0)] * N
    pw = [Fr(1)] + [Fr(0)] * (N - 1)
    for k in range(1, N):
        pw = [sum(pw[i] * a[n - i] for i in range(n + 1)) for n in range(N)]
        res = [res[n] + pw[n] / k for n in range(N)]
    return res


for name, cls in [("atom", atom), ("two_atoms", two_atoms), ("posint", posint)]:
    a = [Fr(count(cls, n)) for n in range(N)]
    form = dilation_sum(lambda k: Fr(totient(k), k), neg_log_one_sub(a))
    print(f"cyc({name}) brute:", counts(cycles(cls)), " formula:", [str(c) for c in form])
print("negative control, w = 1/k instead of phi(k)/k, two_atoms:",
      [str(c) for c in dilation_sum(lambda k: Fr(1, k),
                                    neg_log_one_sub([Fr(0), Fr(2)] + [Fr(0)] * (N - 2)))])
print("necklace formula n*N(n,k) = sum_{d|n} phi(d) k^{n/d}:")
for k in [0, 1, 2, 3]:
    letters = [(f"c{i}", 1) for i in range(k)]
    br = counts(cycles(letters, 8))[:8] if k > 0 else [0] * 8
    if k > 0:
        br[0] = 1  # the empty cycle has length 0
    else:
        br[0] = 1
    lhs = [n * br[n] for n in range(8)]
    rhs = [sum(totient(d) * k ** (n // d) for d in divisors(n)) for n in range(8)]
    print(f"  k={k}: N(n,k) = {br}, n*N = {lhs}, rhs = {rhs}")
print("negative control sum_{d|n} phi(d) k^d (exponent d instead of n/d), k=2:",
      [sum(totient(d) * 2 ** d for d in divisors(n)) for n in range(8)])

# ---------- labelled classes ----------
print("== labelled classes ==")


def set_partitions(s):
    s = list(s)
    if not s:
        yield []
        return
    first, rest = s[0], s[1:]
    for p in set_partitions(rest):
        yield [[first]] + p
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]


def lab_count_set(a, n):
    return sum(sp.prod([a[len(B)] for B in P]) for P in set_partitions(range(n)))


def lab_count_seq(a, n):
    tot = 0
    for k in range(0, n + 1):
        for f in product(range(k), repeat=n):
            if set(f) == set(range(k)):
                tot += sp.prod([a[f.count(i)] for i in range(k)])
    return tot


def lab_count_cyc(a, n):
    tot = 0
    for P in set_partitions(range(n)):
        if not P:
            continue
        k = len(P)
        tot += factorial(k - 1) * sp.prod([a[len(B)] for B in P])
    return tot


def lab_count_prod(a, b, n):
    return sum(comb(n, k) * a[k] * b[n - k] for k in range(n + 1))


M = 7
Z = [0, 1] + [0] * (M + 2)          # one object on one label
U = [0] + [1] * (M + 2)              # one object on every nonempty label set
print("Z counts:", Z[:M])
print("U counts:", U[:M])
print("set(U) (Bell):", [lab_count_set(U, n) for n in range(M)])
print("set(Z):", [lab_count_set(Z, n) for n in range(M)])
print("seq(Z):", [lab_count_seq(Z, n) for n in range(M)])
print("seq(U) (ordered set partitions):", [lab_count_seq(U, n) for n in range(M)])
print("cyc(Z):", [lab_count_cyc(Z, n) for n in range(M)])
print("cyc(U):", [lab_count_cyc(U, n) for n in range(M)])
print("prod(Z, Z):", [lab_count_prod(Z, Z, n) for n in range(M)])
print("prod(U, U):", [lab_count_prod(U, U, n) for n in range(M)])
print("sum(Z, U):", [Z[n] + U[n] for n in range(M)])
egf = lambda e: [sp.factorial(n) * c for n, c in enumerate(series_coeffs(e, M))]
print("egf check exp(e^x - 1):", egf(sp.exp(sp.exp(x) - 1)))
print("egf check 1/(2 - e^x):", egf(1 / (2 - sp.exp(x))))
print("egf check log 1/(1 - x):", egf(sp.log(1 / (1 - x))))
print("egf check log 1/(2 - e^x):", egf(sp.log(1 / (2 - sp.exp(x)))))
print("egf check (e^x - 1)^2:", egf((sp.exp(x) - 1) ** 2))
print("negative control: unlabelled product of Z and Z at size 2 is 1, labelled is",
      lab_count_prod(Z, Z, 2))
print("negative control: cycles counted as sequences, cyc(Z) would be n!:",
      [lab_count_seq(Z, n) for n in range(M)])
# blockProductSum with c = counts of U equals Bell
print("labelled seq with a size-0 object: surjections onto Fin k ignore A_0;"
      " egf_seq needs A_0 = 0. With A = 1 + Z: 1 - egf A = -x has no inverse.")

print("== 4.5 compositional formula ==")
print("f = 1, g = 1 on positive sizes:", [lab_count_set(U, n) for n in range(M)])
comp = [sum(factorial(len(P) - 1) if P else 0 for P in set_partitions(range(n))) for n in range(M)]
print("f(k) = (k-1)! (f(0) = 0), g = 1 on positive sizes:", comp)

print("== MSET product factor by multichoose (pre-review round 1) ==")


def multichoose(c, j):
    return comb(c + j - 1, j) if j > 0 else 1


for c in [0, 1, 2, 3]:
    fac = [multichoose(c, j) for j in range(6)]
    inv = series_coeffs((1 - x) ** (-c), 6)
    print(f"c={c}: multichoose c j = {fac}, [x^j](1-x)^-c = {inv}")
A = [0, 1, 2, 1] + [0] * (N - 4)
prodf = sp.Integer(1)
for n in range(1, N):
    prodf *= sum(multichoose(A[n], j) * x**(n * j) for j in range(N // n + 1))
print("class with counts 0,1,2,1: product of multichoose factors:", series_coeffs(prodf),
      " exp(polyaExponent):", [int(v) for v in exp_series(polya(A))])
