"""Checks for Layers 5 and 6 (unlabelled trees; Catalan families and Narayana numbers).

Trees: all labelled trees on Fin n are enumerated from Pruefer codes, and isomorphism classes of
rooted, free, edge-rooted and arc-rooted trees are counted by canonical forms (AHU encodings;
the centre for free trees). Catalan families are enumerated from the definitions in
Suggested.lean. Run: python3 checks_layers_5_6.py
"""
from fractions import Fraction as Fr
from itertools import product, permutations, combinations
from math import comb, factorial
import sympy as sp

# ---------------- trees ----------------


def pruefer_trees(n):
    if n == 1:
        yield []
        return
    if n == 2:
        yield [(0, 1)]
        return
    for code in product(range(n), repeat=n - 2):
        deg = [1] * n
        for c in code:
            deg[c] += 1
        edges = []
        code = list(code)
        for c in code:
            leaf = min(i for i in range(n) if deg[i] == 1)
            edges.append((leaf, c))
            deg[leaf] -= 1
            deg[c] -= 1
        u, v = [i for i in range(n) if deg[i] == 1]
        edges.append((u, v))
        yield edges


def adj(n, edges):
    a = {i: [] for i in range(n)}
    for u, v in edges:
        a[u].append(v)
        a[v].append(u)
    return a


def canon_rooted(a, r, parent=None):
    return "(" + "".join(sorted(canon_rooted(a, c, r) for c in a[r] if c != parent)) + ")"


def canon_free(n, a):
    return min(canon_rooted(a, r) for r in range(n))


def tree_counts(nmax):
    res = {}
    for n in range(1, nmax + 1):
        rooted, free, edge, arc = set(), set(), set(), set()
        for edges in pruefer_trees(n):
            a = adj(n, edges)
            free.add(canon_free(n, a))
            for r in range(n):
                rooted.add(canon_rooted(a, r))
            for (u, v) in edges:
                cu = canon_rooted(a, u, v)
                cv = canon_rooted(a, v, u)
                edge.add(tuple(sorted((cu, cv))))
                arc.add((cu, cv))
                arc.add((cv, cu))
        res[n] = (len(rooted), len(free), len(edge), len(arc))
    return res


NT = 7
tc = tree_counts(NT)
T = [0] + [tc[n][0] for n in range(1, NT + 1)]
t = [0] + [tc[n][1] for n in range(1, NT + 1)]
E = [0] + [tc[n][2] for n in range(1, NT + 1)]
Ar = [0] + [tc[n][3] for n in range(1, NT + 1)]
print("== tree classes, sizes 0..%d ==" % NT)
print("rooted:", T)
print("free:", t)
print("edge-rooted:", E)
print("arc-rooted:", Ar)
print("labelled rooted n^{n-1} for comparison (negative control):",
      [0] + [n ** (n - 1) for n in range(1, NT + 1)])
print("dissymmetry rooted + edge == free + arc:",
      [T[n] + E[n] for n in range(NT + 1)], [t[n] + Ar[n] for n in range(NT + 1)])
T2 = [sum(T[k] * T[n - k] for k in range(n + 1)) for n in range(NT + 1)]
Tx2 = [T[n // 2] if n % 2 == 0 else 0 for n in range(NT + 1)]
print("arc == T^2:", Ar == T2, " T^2 =", T2)
print("2 edge == T^2 + T(x^2):", [2 * e for e in E] == [T2[n] + Tx2[n] for n in range(NT + 1)])
print("Otter 2t == 2T - T^2 + T(x^2):",
      [2 * v for v in t] == [2 * T[n] - T2[n] + Tx2[n] for n in range(NT + 1)])
print("negative control: free trees counted as T - T^2/2 (dropping T(x^2)):",
      [Fr(2 * T[n] - T2[n], 2) for n in range(NT + 1)])


# Polya recursion with many more terms
def polya_rooted(nmax):
    T = [0, 1]
    for n in range(1, nmax):
        # (n) T_{n+1} = sum_{k=1}^{n} (sum_{d|k} d T_d) T_{n-k+1}
        s = 0
        for k in range(1, n + 1):
            s += sum(d * T[d] for d in range(1, k + 1) if k % d == 0) * T[n - k + 1]
        T.append(s // n)
    return T


TP = polya_rooted(14)
print("rooted trees from T = x exp(sum T(x^k)/k), sizes 0..14:", TP)
TP2 = [sum(TP[k] * TP[n - k] for k in range(n + 1)) for n in range(len(TP))]
TPx2 = [TP[n // 2] if n % 2 == 0 else 0 for n in range(len(TP))]
print("free trees by Otter, sizes 0..14:",
      [(2 * TP[n] - TP2[n] + TPx2[n]) // 2 for n in range(len(TP))])
print("Butcher theta_1..theta_10 (RungeKuttaOrderTheoryAndBSeries 2.3): 1,1,2,4,9,20,48,115,286,719")

# ---------------- triangulations ----------------
print("== triangulations ==")


def is_diag(N, d):
    i, j = d
    return i + 2 <= j and not (i == 0 and j + 1 == N)


def crosses(d, e):
    return (d[0] < e[0] < d[1] < e[1]) or (e[0] < d[0] < e[1] < d[1])


def noncrossing_sets(diags):
    """all sets of pairwise noncrossing diagonals, built incrementally"""
    out = []

    def go(i, T):
        if i == len(diags):
            out.append(tuple(T))
            return
        go(i + 1, T)
        d = diags[i]
        if not any(crosses(d, e) for e in T):
            go(i + 1, T + [d])
    go(0, [])
    return out


def triangulations(N, maximal=True, diag=None):
    diag = diag or is_diag
    diags = [(i, j) for i in range(N) for j in range(N) if diag(N, (i, j))]
    out = []
    for T in noncrossing_sets(diags):
        if maximal and any(not any(crosses(d, e) for e in T) for d in diags if d not in T):
            continue
        out.append(T)
    return out


cat = [comb(2 * n, n) // (n + 1) for n in range(12)]
print("catalan:", cat[:9])
for N in range(2, 11):
    tr = triangulations(N)
    print(f"N={N}: diagonals {sum(1 for i in range(N) for j in range(N) if is_diag(N, (i, j)))},"
          f" triangulations {len(tr)}, sizes {sorted(set(len(T) for T in tr))}")
print("negative control, noncrossing sets without maximality:",
      [len(triangulations(N, maximal=False)) for N in range(2, 8)])


def is_diag_bad(N, d):
    i, j = d
    return i + 2 <= j


print("negative control, side (0, N-1) admitted as a diagonal: diagonal counts N=2..9",
      [sum(1 for i in range(N) for j in range(N) if is_diag_bad(N, (i, j))) for N in range(2, 10)],
      "vs N(N-3)/2 =", [N * (N - 3) // 2 for N in range(2, 10)])
print("  (the triangulation counts are unchanged, since the side crosses nothing:",
      [len(triangulations(N, diag=is_diag_bad)) for N in range(2, 10)], ")")

# ---------------- patterns ----------------
print("== pattern avoidance ==")


def contains(sigma, pi):
    n, k = len(sigma), len(pi)
    for pos in combinations(range(n), k):
        if all((sigma[pos[i]] < sigma[pos[j]]) == (pi[i] < pi[j]) for i in range(k) for j in range(k)):
            return True
    return False


def contains_consecutive(sigma, pi):
    n, k = len(sigma), len(pi)
    for s in range(n - k + 1):
        pos = range(s, s + k)
        if all((sigma[pos[i]] < sigma[pos[j]]) == (pi[i] < pi[j]) for i in range(k) for j in range(k)):
            return True
    return False


p231 = (1, 2, 0)  # finRotate 3: 0 -> 1, 1 -> 2, 2 -> 0
print("finRotate 3 one-line (0-indexed):", p231)
for pat, name in [((1, 2, 0), "231"), ((0, 2, 1), "132"), ((1, 0, 2), "213"), ((2, 0, 1), "312"),
                  ((0, 1, 2), "123"), ((2, 1, 0), "321")]:
    print(name, [sum(1 for s in permutations(range(n)) if not contains(s, pat)) for n in range(8)])
print("negative control consecutive 231-avoidance:",
      [sum(1 for s in permutations(range(n)) if not contains_consecutive(s, p231)) for n in range(7)])
print("length-4 pattern 1342 (0-indexed (0,2,3,1)) at n = 4:",
      sum(1 for s in permutations(range(4)) if not contains(s, (0, 2, 3, 1))))
print("identity of Fin 3 contains 231:", contains((0, 1, 2), p231),
      "; finRotate 3 contains itself:", contains(p231, p231))
print("sigma = 2 4 1 3 (0-idx (1,3,0,2)) contains 231:", contains((1, 3, 0, 2), p231))
print("permutations of Fin 2 containing a length-3 pattern:",
      sum(1 for s in permutations(range(2)) if contains(s, p231)))

# ---------------- SYT ----------------
print("== standard Young tableaux ==")


def hook_count(shape):
    cells = [(i, j) for i, r in enumerate(shape) for j in range(r)]
    conj = [sum(1 for r in shape if r > j) for j in range(shape[0])] if shape else []
    h = 1
    for (i, j) in cells:
        h *= (shape[i] - j - 1) + (conj[j] - i - 1) + 1
    return factorial(len(cells)) // h


def syt_brute(shape):
    # count linear extensions of the cell poset
    cells = [(i, j) for i, r in enumerate(shape) for j in range(r)]
    from functools import lru_cache

    @lru_cache(None)
    def go(filled):
        if len(filled) == len(cells):
            return 1
        tot = 0
        for c in cells:
            if c in filled:
                continue
            i, j = c
            if (i == 0 or (i - 1, j) in filled) and (j == 0 or (i, j - 1) in filled):
                tot += go(tuple(sorted(filled + (c,))))
        return tot
    return go(())


print("rect 2 n (shape (n,n)), hook formula:", [hook_count([n, n]) if n else 1 for n in range(9)])
print("rect 2 n, brute force:", [syt_brute((n, n)) if n else 1 for n in range(7)])
print("negative control rect n n:", [hook_count([n] * n) if n else 1 for n in range(5)])
print("negative control shape (n, n-1):", [hook_count([n, n - 1]) if n > 1 else 1 for n in range(1, 8)])

# ---------------- Narayana ----------------
print("== Narayana numbers ==")


def narayana(n, k):
    if k == 0:
        return 1 if n == 0 else 0
    return comb(n, k) * comb(n, k - 1) // n if n else 0


def dyck(n):
    out = []

    def go(w, u, d):
        if u == n and d == n:
            out.append(w)
            return
        if u < n:
            go(w + "U", u + 1, d)
        if d < u:
            go(w + "D", u, d + 1)
    go("", 0, 0)
    return out


def peaks(w):
    return sum(1 for a, b in zip(w, w[1:]) if (a, b) == ("U", "D"))


def valleys(w):
    return sum(1 for a, b in zip(w, w[1:]) if (a, b) == ("D", "U"))


for n in range(0, 8):
    ws = dyck(n)
    row = [sum(1 for w in ws if peaks(w) == k) for k in range(n + 2)]
    print(f"n={n}: peaks {row}  narayana {[narayana(n, k) for k in range(n + 2)]}"
          f"  sum {sum(row)}  catalan {cat[n]}")
print("numPeaks: UD", peaks("UD"), " UUDD", peaks("UUDD"), " UDUD", peaks("UDUD"),
      " UUDUDD", peaks("UUDUDD"), "; valleys of UDUD:", valleys("UDUD"))
print("symmetry N(n,k) = N(n,n+1-k), n=1..9:",
      all(narayana(n, k) == narayana(n, n + 1 - k) for n in range(1, 10) for k in range(1, n + 1)))
print("negative control: naive formula C(n,k)C(n,k-1)/n with truncated k-1 at (1,0):",
      comb(1, 0) * comb(1, 0) // 1, " vs narayana(1,0) =", narayana(1, 0))
print("negative control: valley count distribution n=4:",
      [sum(1 for w in dyck(4) if valleys(w) == k) for k in range(5)])
print("mul_narayana n*N(n,k) == C(n,k)C(n,k-1) for 1<=k, n<=9:",
      all(n * narayana(n, k) == comb(n, k) * comb(n, k - 1) for n in range(10) for k in range(1, 11)))
# noncrossing partitions with j+1 blocks: Tau Ceti card_fin_mul_card_parts_eq n*#NC = C(n,j+1)C(n,j)
print("Tau Ceti NC count n*#NC(n, j+1 blocks) = C(n,j+1)C(n,j) = n*N(n,j+1), n=4:",
      [comb(4, j + 1) * comb(4, j) for j in range(4)], [4 * narayana(4, j + 1) for j in range(4)])

x, tt = sp.symbols('x t')
NG = 9
G = sum(sum(narayana(n, k) * tt**k for k in range(n + 1)) * x**n for n in range(NG + 1))
F = G - 1
expr = sp.expand(x * F**2 + (x * tt + x - 1) * F + x * tt)
low = [sp.expand(expr.coeff(x, n)) for n in range(NG + 1)]
print("x F^2 + (xt + x - 1) F + xt, coefficients of x^0..x^%d:" % NG, low)
expr2 = sp.expand(x * F**2 + (x * tt + x - 1) * F + x)
print("negative control with constant term x instead of xt, coefficient of x^1:",
      sp.expand(expr2.coeff(x, 1)))

print("== labelled negative control for 5.2 ==")
xs = sp.symbols('x')
Tl = sp.Integer(0)
for _ in range(8):
    Tl = sp.series(xs * sp.exp(Tl), xs, 0, 8).removeO()
print("n! [x^n] of the solution of T = x exp T:", [sp.factorial(n) * Tl.coeff(xs, n) for n in range(8)])
