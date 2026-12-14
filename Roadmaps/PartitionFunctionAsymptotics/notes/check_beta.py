"""2.2 Check (pre-review question 2): Frobenius arms from Tau Ceti's beta numbers.

betaNumber mu r i = rowLen i + (r - 1 - i) with r = colLen 0 (the number of rows).
Claim: frobeniusArms mu = {b - r | b a beta number of a row i < r, b >= r}.
Run: python3 -I check_beta.py > check_beta.out
"""
def partitions(n, m=None):
    if m is None: m = n
    if n == 0: yield (); return
    for k in range(min(n, m), 0, -1):
        for rest in partitions(n - k, k): yield (k,) + rest

def arms(lam):
    d = sum(1 for i, l in enumerate(lam) if l > i)
    return {lam[i] - i - 1 for i in range(d)}

def betas(lam):
    r = len(lam)
    return [lam[i] + (r - 1 - i) for i in range(r)], r

cnt = 0
for n in range(0, 21):
    for lam in partitions(n):
        b, r = betas(lam)
        assert arms(lam) == {x - r for x in b if x >= r}, lam
        cnt += 1
print("checked", cnt, "partitions of n <= 20")
b, r = betas((7, 7, 4, 2, 1))
print("77421: r =", r, "betas", b, "arms", sorted(arms((7, 7, 4, 2, 1)), reverse=True))
