"""Checks of the combinatorial layers (1 and 2) of PartitionFunctionAsymptotics.

Run: python3 check_combinatorics.py > check_combinatorics.out
"""
from functools import lru_cache
from itertools import combinations
from sympy import divisors, divisor_sigma

N = 40

def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

P = {n: list(partitions(n)) for n in range(N + 1)}
p = [len(P[n]) for n in range(N + 1)]
print("p(0..12) =", p[:13])
print("p(10) =", p[10], "(DLMF 27.14(iii): 42)")

def count_restricted(n, s):
    return sum(1 for lam in P[n] if all(s(x) for x in lam))

# Layer 1.1: total number of parts equal to d over partitions of n
for n in range(0, 16):
    for d in range(1, 6):
        lhs = sum(lam.count(d) for lam in P[n])
        rhs = sum(p[n - j * d] for j in range(1, n + 1) if j * d <= n)
        assert lhs == rhs, (n, d)
print("sum of count d over partitions of n == sum_j p(n - j d): ok for n<16, d<6")
print("example n=4, d=1:", sum(lam.count(1) for lam in P[4]), "= p(3)+p(2)+p(1)+p(0) =",
      p[3] + p[2] + p[1] + p[0])

# Layer 1.2: restricted divisor-sum recurrence (DLMF 26.10.11)
preds = {
    "all": lambda x: True,
    "odd": lambda x: x % 2 == 1,
    "le3": lambda x: x <= 3,
    "even": lambda x: x % 2 == 0,
    "none": lambda x: False,
}
for name, s in preds.items():
    for n in range(0, 25):
        lhs = n * count_restricted(n, s)
        rhs = sum(sum(d for d in divisors(k) if s(d)) * count_restricted(n - k, s)
                  for k in range(1, n + 1))
        assert lhs == rhs, (name, n)
print("n p_S(n) = sum_k sigma_S(k) p_S(n-k): ok for S in", list(preds), "n<25")
print("n=4, all parts: 4*5 =", 4 * 5, "; sum =",
      sum(int(divisor_sigma(k)) * p[4 - k] for k in range(1, 5)))
print("sigma(1..4) =", [int(divisor_sigma(k)) for k in range(1, 5)])
# negative control: sigma_0 (number of divisors) in place of sigma_1
bad = sum(int(divisor_sigma(k, 0)) * p[4 - k] for k in range(1, 5))
print("negative control with number of divisors at n=4:", bad, "!= 20")
# distinct parts recurrence (DLMF 26.10.6): odd divisors
for n in range(0, 25):
    dist = lambda m: sum(1 for lam in P[m] if len(set(lam)) == len(lam))
    lhs = n * dist(n)
    rhs = sum(sum(d for d in divisors(k) if d % 2 == 1) * dist(n - k) for k in range(1, n + 1))
    assert lhs == rhs
print("distinct parts: n q(n) = sum_k sigma_odd(k) q(n-k): ok n<25")
# n = 0 and the restricted-empty case
print("n=0: both sides 0; S empty, n=3: lhs", 3 * count_restricted(3, preds["none"]),
      "rhs 0")

# Layer 1.3: pentagonal log-derivative: k e_k = - sum_{j=1}^k sigma(j) e_{k-j}
M = 30
e = [0] * (M + 1)
for k in range(-10, 11):
    m = k * (3 * k - 1) // 2
    if 0 <= m <= M:
        e[m] += 1 if k % 2 == 0 else -1
print("pentagonal coefficients e_0..e_15:", e[:16])
for k in range(0, M + 1):
    lhs = k * e[k]
    rhs = -sum(int(divisor_sigma(j)) * e[k - j] for j in range(1, k + 1))
    assert lhs == rhs, k
print("k e_k = -sum sigma(j) e_{k-j}: ok k<=30")

# Layer 2: conjugates, Durfee size, Frobenius coordinates
def conj(lam):
    if not lam:
        return ()
    return tuple(sum(1 for x in lam if x >= j) for j in range(1, lam[0] + 1))

def durfee(lam):
    return sum(1 for i, x in enumerate(lam) if x >= i + 1)

def frob(lam):
    d = durfee(lam)
    lc = conj(lam)
    return (tuple(lam[i] - i - 1 for i in range(d)), tuple(lc[i] - i - 1 for i in range(d)))

print("durfee(7,5,3,3,2) =", durfee((7, 5, 3, 3, 2)), "(Stanley Fig. 1.18: 3)")
print("frob(7,7,4,2,1) =", frob((7, 7, 4, 2, 1)), "(Stanley Ex. 1.70 solution: (6 5 1 | 4 2 0))")
print("conj(7,7,4,2,1) =", conj((7, 7, 4, 2, 1)))
for n in range(0, 21):
    seen = set()
    for lam in P[n]:
        A, B = frob(lam)
        d = durfee(lam)
        assert durfee(conj(lam)) == d
        assert d * d <= n
        assert sum(A) + sum(B) + d == n
        assert all(A[i] > A[i + 1] for i in range(len(A) - 1))
        assert frob(conj(lam)) == (B, A)
        seen.add((A, B))
    # surjectivity: all pairs of strictly decreasing sequences of equal length with size n
    count_pairs = 0
    for r in range(0, n + 1):
        if r * r > n:
            break
        sums = {}
        for A in combinations(range(n), r):
            sums[sum(A)] = sums.get(sum(A), 0) + 1
        count_pairs += sum(c * sums.get(n - r - a, 0) for a, c in sums.items())
    assert count_pairs == len(seen) == p[n], n
print("Frobenius: injective, image = equal-length pairs, size formula: ok n<=20")
print("negative control: size without the +d term at (1):", sum(frob((1,))[0]) + sum(frob((1,))[1]),
      "!= 1")

# self-conjugate partitions
def sc(n):
    return [lam for lam in P[n] if conj(lam) == lam]

def odd_distinct(n):
    return [lam for lam in P[n] if all(x % 2 for x in lam) and len(set(lam)) == len(lam)]

scs = [len(sc(n)) for n in range(N + 1)]
ods = [len(odd_distinct(n)) for n in range(N + 1)]
assert scs == ods
print("sc(0..20) =", scs[:21])
print("sc(n) = #oddDistincts(n): ok n<=40")
print("hook decomposition of (6,6,5,3,3,2):", [2 * a + 1 for a in frob((6, 6, 5, 3, 3, 2))[0]],
      "(Charalambides Remark 10.4: 11+9+5)")
print("hook decomposition of (5,4,4,3,1):", [2 * a + 1 for a in frob((5, 4, 4, 3, 1))[0]],
      "(Stanley Fig. 1.16: 9,5,3)")
print("negative control: (2,1) self-conjugate?", conj((2, 1)) == (2, 1),
      "; (2) self-conjugate?", conj((2,)) == (2,))
# product prod_{i>=0}(1+q^{2i+1}) coefficients
c = [1] + [0] * N
for m in range(1, N + 1, 2):
    for k in range(N, m - 1, -1):
        c[k] += c[k - m]
assert c == scs
print("coefficients of prod(1+q^(2i+1)) agree with sc(n) up to 40")
print("negative control prod(1+q^i) (distinct parts) at q^3:",
      len([l for l in P[3] if len(set(l)) == len(l)]), "!= sc(3) =", scs[3])

# Durfee squares of self-conjugate partitions
def parts_le(m, k):
    return sum(1 for lam in P[m] if all(x <= k for x in lam))

for n in range(0, N + 1):
    for k in range(0, 7):
        lhs = sum(1 for lam in sc(n) if durfee(lam) == k)
        if n >= k * k and (n - k * k) % 2 == 0:
            rhs = parts_le((n - k * k) // 2, k)
        else:
            rhs = 0
        assert lhs == rhs, (n, k)
print("#{sc of n with Durfee k} = #{partitions of (n-k^2)/2 with parts <= k}: ok n<=40, k<7")
print("n=9: by Durfee size", [sum(1 for l in sc(9) if durfee(l) == k) for k in range(4)])
print("example n=9, k=1: (n-1)/2 = 4, partitions of 4 into parts <= 1:", parts_le(4, 1))

# Layer 5: eta-quotient forms of the generating functions, as formal power series to degree 60
L = 60
def pseries(step):
    """coefficients of P(q^step) = 1/prod(1 - q^(step k)) up to degree L"""
    c = [1] + [0] * L
    for k in range(step, L + 1, step):
        for n in range(k, L + 1):
            c[n] += c[n - k]
    return c
def mul(a, b):
    return [sum(a[i] * b[n - i] for i in range(n + 1)) for n in range(L + 1)]
def inv(a):
    r = [0] * (L + 1); r[0] = 1
    for n in range(1, L + 1):
        r[n] = -sum(a[i] * r[n - i] for i in range(1, n + 1))
    return r
P1, P2, P4 = pseries(1), pseries(2), pseries(4)
dist_c = [1] + [0] * L
for k in range(1, L + 1):
    for n in range(L, k - 1, -1):
        dist_c[n] += dist_c[n - k]
sc_c = [1] + [0] * L
for k in range(1, L + 1, 2):
    for n in range(L, k - 1, -1):
        sc_c[n] += sc_c[n - k]
assert mul(P1, inv(P2)) == dist_c
print("coefficients of P(q)/P(q^2) = q(n) up to degree 60: ok")
assert mul(mul(P1, P4), inv(mul(P2, P2))) == sc_c
print("coefficients of P(q)P(q^4)/P(q^2)^2 = sc(n) up to degree 60: ok")
print("negative control P(q)/P(q)^2 = 1/P(q): coefficient of q is", inv(P1)[1], "!= q(1) = 1")
print("negative control P(q)P(q^4)/P(q^2): coefficient of q^2 is", mul(mul(P1, P4), inv(P2))[2],
      "!= sc(2) = 0")
