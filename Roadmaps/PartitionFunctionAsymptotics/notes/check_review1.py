# Checks touched in the answer to upstream review 1 (2.2 and 2.3)
def parts(n, m=None):
    m = n if m is None else m
    if n == 0: yield (); return
    for k in range(min(n, m), 0, -1):
        for r in parts(n - k, k): yield (k,) + r
def conj(l): return tuple(sum(1 for x in l if x > j) for j in range(l[0])) if l else ()
def durfee(l): return sum(1 for i, x in enumerate(l) if x > i)
def arms(l): return {l[i] - i - 1 for i in range(durfee(l))}
def legs(l): return arms(conj(l))
def armLength(l, i, j): return max((l[i] if i < len(l) else 0) - j - 1, 0)
def legLength(l, i, j):
    c = conj(l); return max((c[j] if j < len(c) else 0) - i - 1, 0)
# bridge, strict decrease, size formula, transposition, injectivity, surjectivity for n <= 20
for n in range(0, 21):
    seen = {}
    for l in parts(n):
        r = durfee(l)
        a = [armLength(l, i, i) for i in range(r)]; b = [legLength(l, i, i) for i in range(r)]
        assert arms(l) == set(a) and legs(l) == set(b)
        assert all(a[i] > a[i+1] for i in range(r-1)) and all(b[i] > b[i+1] for i in range(r-1))
        assert len(arms(l)) == r == len(legs(l)) == durfee(conj(l))
        assert sum(a) + sum(b) + r == n
        assert arms(conj(l)) == legs(l) and legs(conj(l)) == arms(l)
        key = (frozenset(a), frozenset(b)); assert key not in seen; seen[key] = l
    # image = all equal-size pairs with sum A + sum B + #A = n
    from itertools import combinations
    cnt = 0
    for r in range(0, 6):
        for A in combinations(range(n + 1), r):
            if sum(A) + r > n: continue
            for B in combinations(range(n + 1), r):
                if sum(A) + sum(B) + r == n:
                    cnt += 1; assert (frozenset(A), frozenset(B)) in seen
    assert cnt == len(seen)
print("bridge, set form, injectivity, image: ok for n <= 20")
for m in range(0, 6):
    for k in range(0, 6):
        l = (m + 1,) + (1,) * k
        assert (arms(l), legs(l)) == ({m}, {k})
        if m >= 1: l2 = (m,) + (1,) * k; assert (arms(l2), legs(l2)) == ({m - 1}, {k})
print("hook (m+1, 1^k) -> ({m},{k}); (m, 1^k) -> ({m-1},{k})")
print("(2,2):", arms((2, 2)), legs((2, 2)))
l = (2, 1); print("(2,1): arms", arms(l), "all rows:", {max(l[i] - i - 1, 0) for i in range(len(l))})
print("77421:", sorted(arms((7,7,4,2,1)), reverse=True), sorted(legs((7,7,4,2,1)), reverse=True), conj((7,7,4,2,1)))
for n in (2, 3):
    P = list(parts(n)); print(n, P, [conj(l) for l in P], "sc =", sum(1 for l in P if conj(l) == l))
