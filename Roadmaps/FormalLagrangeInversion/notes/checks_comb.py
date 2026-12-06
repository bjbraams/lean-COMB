"""Combinatorial checks (README Layers 5-7). Run: python3 checks_comb.py"""
import itertools, random
from fractions import Fraction as Fr
from math import comb, factorial
import sympy as sp

def report(name, ok, detail=""):
    print(("OK  " if ok else "FAIL"), name, detail)

def good(l):  # all partial sums positive
    s = 0
    for a in l:
        s += a
        if s <= 0:
            return False
    return True

def count_good_rotations(l):
    return sum(good(l[j:] + l[:j]) for j in range(len(l)))

# 5.1 Raney: sum 1 -> exactly one good rotation
ex = [3, -5, 2, -2, 3, 0]
goods = [j for j in range(6) if good(ex[j:] + ex[:j])]
report("GKP p.360 example <3,-5,2,-2,3,0>: one good rotation, index 4 (List.rotate 4)", goods == [4], str(goods))
random.seed(1)
ok = True
for _ in range(3000):
    m = random.randint(1, 8)
    l = [random.randint(-6, 6) for _ in range(m - 1)]
    l.append(1 - sum(l))
    ok = ok and count_good_rotations(l) == 1
report("random integer lists with sum 1 (m<=8, entries in [-6,6] + balancing entry)", ok)
report("m = 1: [1] has one good rotation", count_good_rotations([1]) == 1)
# generalized: entries <= 1, sum k
ex2 = [-2, 1, -1, 0, 1, 1, -1, 1, 1, 1]
report("GKP p.363 example: two good rotations", count_good_rotations(ex2) == 2)
ok = True
for _ in range(3000):
    m = random.randint(1, 9)
    l = [random.randint(-4, 1) for _ in range(m)]
    k = sum(l)
    if k >= 1:
        ok = ok and count_good_rotations(l) == k
report("random lists with entries <= 1 and sum k >= 1: exactly k good rotations", ok)
report("negative control: [3,-1] (sum 2, an entry > 1) has 1 good rotation, not 2",
       count_good_rotations([3, -1]) == 1)
report("negative control: sum 0 list [1,-1] has no good rotation",
       count_good_rotations([1, -1]) == 0)
report("rotations counted by index: [1,0,1,0] sum 2 has rotations 0 and 2 good (same word)",
       [j for j in range(4) if good([1, 0, 1, 0][j:] + [1, 0, 1, 0][:j])] == [0, 2])

# Plane trees as nested tuples; degrees in depth-first order
def trees(n):
    if n == 1:
        return [()]
    res = []
    for fo in forests(n - 1):
        res.append(fo)
    return res

from functools import lru_cache
@lru_cache(None)
def forests_k(n, k):
    """tuples of k trees with n vertices in total"""
    if k == 0:
        return [()] if n == 0 else []
    res = []
    for m in range(1, n - k + 2):
        for t in trees_c(m):
            for rest in forests_k(n - m, k - 1):
                res.append((t,) + rest)
    return res

@lru_cache(None)
def trees_c(n):
    if n < 1:
        return []
    # a tree with n vertices: root + forest with n-1 vertices, any number of trees
    res = []
    for k in range(0, n):
        res.extend(forests_k(n - 1, k))
    return res

def forests(n):
    res = []
    for k in range(0, n + 1):
        res.extend(forests_k(n, k))
    return res

def degrees(t):
    out = [len(t)]
    for c in t:
        out.extend(degrees(c))
    return out

def fdegrees(f):
    out = []
    for t in f:
        out.extend(degrees(t))
    return out

report("plane trees n=1..7: 1,1,2,5,14,42,132",
       [len(trees_c(n)) for n in range(1, 8)] == [1, 1, 2, 5, 14, 42, 132])

# symbolic weights t0..t6
T = sp.symbols('t0:8')
N = 8
def smul(a, b):
    c = [0] * N
    for i in range(N):
        for j in range(N - i):
            c[i + j] += a[i] * b[j]
    return [sp.expand(z) for z in c]

def spow(a, k):
    r = [1] + [0] * (N - 1)
    for _ in range(k):
        r = smul(r, a)
    return r

def ssubst(f, g):
    r = [0] * N
    gp = [1] + [0] * (N - 1)
    for k in range(N):
        r = [r[i] + f[k] * gp[i] for i in range(N)]
        gp = smul(gp, g)
    return [sp.expand(z) for z in r]

phi = list(T[:N])
f = [0] * N
for _ in range(N + 1):
    f = [0] + ssubst(phi, f)[: N - 1]
ok = True
for n in range(1, N):
    s = sum(sp.prod([T[d] for d in degrees(t)]) for t in trees_c(n))
    ok = ok and sp.expand(s - f[n]) == 0
report("15.5: [x^n] f = sum over plane trees of prod t_deg, n = 1..7 (symbolic t)", ok)
report("  s1, s2, s3 as in EC2 p.41", [f[1], f[2], sp.expand(f[3])] ==
       [T[0], T[0] * T[1], sp.expand(T[0] * T[1] ** 2 + T[0] ** 2 * T[2])])
ok = True
for k in range(0, 5):
    fk = spow(f, k)
    for n in range(0, N):
        s = sum(sp.prod([T[d] for d in fdegrees(fo)]) for fo in forests_k(n, k))
        ok = ok and sp.expand(s - fk[n]) == 0
report("(5.62): [x^n] f^k = sum over forests of k trees, n vertices; k = 0..4, n = 0..7", ok)

# forest codes (BGW 2.1 convention) and the weighted cycle lemma
def luk(w, j):
    return sum(a - 1 for a in w[:j])

def is_forest_code(r, w):
    return all(-r < luk(w, j) for j in range(len(w))) and luk(w, len(w)) == -r

ok = True
for n in range(0, 7):
    for k in range(0, n + 1):
        codes = {tuple(fdegrees(fo)) for fo in forests_k(n, k)}
        words = [w for w in itertools.product(range(n + 1), repeat=n)
                 if sum(w) == n - k and is_forest_code(k, list(w))]
        ok = ok and codes == set(words) and len(codes) == len(forests_k(n, k))
report("BGW 2.1 check: forest codes = depth-first degree words of forests, n <= 6", ok)

ok = True
for n in range(1, 7):
    for k in range(1, n + 1):
        words = [w for w in itertools.product(range(n - k + 1), repeat=n) if sum(w) == n - k]
        lhs = n * sum(sp.prod([T[d] for d in w]) for w in words if is_forest_code(k, list(w)))
        rhs = k * sum(sp.prod([T[d] for d in w]) for w in words)
        ok = ok and sp.expand(lhs - rhs) == 0
report("weighted cycle lemma n*sum_codes = k*sum_all, 1<=k<=n<=6 (symbolic weights)", ok)
# words with k > n via truncated subtraction: zero word is not a code
report("k > n: the zero word of length n is not a forest code of k trees",
       all(not is_forest_code(k, [0] * n) for n in range(0, 5) for k in range(n + 1, n + 4)))

# degree-sequence count, EC2 Thm 5.3.10 at k=1 (BGW 2.6 count by type)
from collections import Counter
ok = True
for n in range(1, 8):
    cnt = Counter(tuple(sorted(Counter(degrees(t)).items())) for t in trees_c(n))
    for typ, c in cnt.items():
        mult = factorial(n)
        for _, ni in typ:
            mult //= factorial(ni)
        ok = ok and n * c == mult
report("count by type: n * #trees of type = multinomial, n <= 7", ok)

# s-ary trees: plane trees with degrees in {0, s}, n internal vertices
def fuss(s, n):
    return comb(s * n + 1, n) // (s * n + 1)
ok = True
for s in range(1, 5):
    for n in range(0, 4):
        V = s * n + 1
        c = sum(1 for t in trees_c(V) if set(degrees(t)) <= {0, s} and degrees(t).count(s) == n) if V <= 9 else None
        if c is not None:
            ok = ok and c == comb(s * n, n) // ((s - 1) * n + 1) == fuss(s, n)
report("s-ary trees with n internal vertices = C(sn,n)/((s-1)n+1) = fussCatalan s n (sn+1 <= 9)", ok)
report("fussCatalan exact division: (sn+1) | C(sn+1, n) for s <= 6, n <= 12",
       all(comb(s * n + 1, n) % (s * n + 1) == 0 for s in range(0, 7) for n in range(0, 13)))
report("fussCatalan 3 n = 1,1,3,12,55,273", [fuss(3, n) for n in range(6)] == [1, 1, 3, 12, 55, 273])
report("fussCatalan 2 n = catalan", [fuss(2, n) for n in range(8)] == [comb(2 * n, n) // (n + 1) for n in range(8)])
report("fussCatalan 1 n = 1", [fuss(1, n) for n in range(8)] == [1] * 8)
report("fussCatalan 0 n = 1,1,0,0", [fuss(0, n) for n in range(5)] == [1, 1, 0, 0, 0])
report("negative control: C(sn,n)/((s-1)n+1) at s = 0 gives 1,0,0 (not C_0 = 1 + x)",
       [comb(0, n) // ((0 - 1) * n + 1 if (0 - 1) * n + 1 > 0 else 1) for n in range(3)] == [1, 0, 0])
