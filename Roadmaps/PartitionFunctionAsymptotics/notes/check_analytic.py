"""Analytic checks of Layers 3-5 of PartitionFunctionAsymptotics (mpmath, 50 digits).

Run: python3 check_analytic.py > check_analytic.out
"""
import mpmath as mp
mp.mp.dps = 50
pi = mp.pi

NMAX = 10000
# partition numbers p(n), distinct parts q(n), self-conjugate sc(n), exact integers
p = [0] * (NMAX + 1); p[0] = 1
for k in range(1, NMAX + 1):
    for n in range(k, NMAX + 1):
        p[n] += p[n - k]
q = [0] * (NMAX + 1); q[0] = 1
for k in range(1, NMAX + 1):
    for n in range(NMAX, k - 1, -1):
        q[n] += q[n - k]
sc = [0] * (NMAX + 1); sc[0] = 1
for k in range(1, NMAX + 1, 2):
    for n in range(NMAX, k - 1, -1):
        sc[n] += sc[n - k]
print("p(100) =", p[100], "(DLMF: 190569292)")
print("p(200) =", p[200], "(DLMF: 3972999029388)")

def P(z):
    """P(z) = sum p(n) z^n via the product, |z| < 1."""
    return 1 / mp.nprod(lambda n: 1 - z ** n, [1, mp.inf])

# 3.1: P(e^{-t}) <= exp(pi^2/(6t)); p(n) <= exp(pi sqrt(2n/3))
for t in [mp.mpf('0.05'), mp.mpf('0.5'), mp.mpf(1), mp.mpf(3)]:
    lhs = P(mp.e ** (-t)); rhs = mp.e ** (pi ** 2 / (6 * t))
    print("t=%s: P(e^-t) = %s <= exp(pi^2/6t) = %s" % (t, mp.nstr(lhs, 10), mp.nstr(rhs, 10)))
    assert lhs <= rhs
worst = max(mp.mpf(p[n]) / mp.e ** (pi * mp.sqrt(mp.mpf(2) * n / 3)) for n in range(0, NMAX + 1))
print("max_{n<=10000} p(n) exp(-pi sqrt(2n/3)) =", mp.nstr(worst, 10), "(<= 1; attained at n=0)")
print("negative control: exp(pi sqrt(n/3)) bound fails at n=100:",
      p[100] > mp.e ** (pi * mp.sqrt(mp.mpf(100) / 3)))

# 3.1: |P(w) - 1| <= exp(r/(1-r)^2) - 1
for w in [mp.mpc('0.3', '0.4'), mp.mpc('-0.9', '0'), mp.mpc('0.5', '-0.5'), mp.mpc('0.95', 0)]:
    r = abs(w)
    lhs = abs(P(w) - 1); rhs = mp.e ** (r / (1 - r) ** 2) - 1
    print("w=%s: |P(w)-1| = %s <= %s" % (mp.nstr(w, 3), mp.nstr(lhs, 8), mp.nstr(rhs, 8)))
    assert lhs <= rhs

# 3.2: eta relation and modular law
def eta(tau):
    qq = mp.e ** (2j * pi * tau)
    return mp.e ** (1j * pi * tau / 12) * mp.nprod(lambda n: 1 - qq ** n, [1, mp.inf])
for z in [mp.mpc(1, 0), mp.mpc('0.3', '0.2'), mp.mpc('2', '-1.5')]:
    lhs = eta(1j * z / (2 * pi)) * P(mp.e ** (-z)); rhs = mp.e ** (-z / 24)
    assert abs(lhs - rhs) < mp.mpf(10) ** -40
    lhs = P(mp.e ** (-z))
    rhs = mp.sqrt(z / (2 * pi)) * mp.e ** (pi ** 2 / (6 * z) - z / 24) * P(mp.e ** (-4 * pi ** 2 / z))
    print("z=%s: P(e^-z) = %s, modular side = %s" % (mp.nstr(z, 3), mp.nstr(lhs, 15), mp.nstr(rhs, 15)))
    assert abs(lhs - rhs) < mp.mpf(10) ** -40 * abs(lhs)
# negative control: sign of z/24
z = mp.mpf(1)
bad = mp.sqrt(z / (2 * pi)) * mp.e ** (pi ** 2 / (6 * z) + z / 24) * P(mp.e ** (-4 * pi ** 2 / z))
print("negative control +z/24 at z=1: ratio", mp.nstr(bad / P(mp.e ** -1), 10))
# at z = 2 pi the two sides are the same point
print("fixed point z=2pi: P(e^{-2pi}) =", mp.nstr(P(mp.e ** (-2 * pi)), 20),
      "; factor sqrt(1) exp(pi/12 - pi/12) = 1")

# 3.3: modular estimate of log P(e^{-t}); remainder log P(e^{-s}) in [0, e^{-s}/(1-e^{-s})^2]
def Lreal(t):
    """log P(e^{-t}) = sum_k 1/(k (e^{kt} - 1)) for real t > 0."""
    return mp.nsum(lambda k: 1 / (k * mp.expm1(k * t)), [1, mp.inf])
for t in [mp.mpf('0.01'), mp.mpf('0.1'), mp.mpf(1), mp.mpf(10)]:
    L = Lreal(t)
    M = pi ** 2 / (6 * t) + mp.log(t / (2 * pi)) / 2 - t / 24
    s = 4 * pi ** 2 / t
    bound = mp.e ** (-s) / (1 - mp.e ** (-s)) ** 2
    print("t=%s: L - M = %s, bound = %s" % (t, mp.nstr(L - M, 8), mp.nstr(bound, 8)))
    assert -mp.mpf(10) ** -30 <= L - M <= bound + mp.mpf(10) ** -30  # nsum precision
print("FS (67): log sqrt(2pi) =", mp.nstr(mp.log(mp.sqrt(2 * pi)), 12))

# 3.4: minor-arc bounds on a grid with refinement.  log P(w) = sum_k w^k / (k (1 - w^k)),
# summed directly in double precision (the product is too slow and inaccurate near |w| = 1).
import numpy as np
def logP(w, K):
    k = np.arange(1, K + 1)
    wk = w ** k
    return np.sum(wk / (k * (1 - wk)))
def logabs(F, w, K):
    return F(w, K).real
logD = lambda w, K: logP(w, K) - logP(w * w, K)
logS = lambda w, K: logP(w, K) + logP(w ** 4, K) - 2 * logP(w * w, K)
def minor_max(F, c, t, ngrid):
    """sup over t<=|theta|<=pi of log(|F(e^{-(t+i th)})|/F(e^{-t})) - (1 - c/t)."""
    K = int(80 / t)
    base = logabs(F, np.exp(-t), K)
    ths = np.linspace(t, np.pi, ngrid + 1)
    vals = [logabs(F, np.exp(-(t + 1j * th)), K) - base - (1 - c / t) for th in ths]
    j = int(np.argmax(vals)); best = vals[j]
    lo, hi = ths[max(j - 1, 0)], ths[min(j + 1, ngrid)]
    for th in np.linspace(lo, hi, 201):
        best = max(best, logabs(F, np.exp(-(t + 1j * th)), K) - base - (1 - c / t))
    return best
for t in [0.05, 0.02, 0.01]:
    mP = minor_max(logP, 1 / 11, t, 3000)
    mD = minor_max(logD, 1 / 22, t, 3000)
    mS = minor_max(logS, 1 / 132, t, 3000)
    print("t=%s: max excess P %.6g, D %.6g, S %.6g (all < 0)" % (t, mP, mD, mS))
    assert mP < 0 and mD < 0 and mS < 0
# negative control: at theta = 0 the excess is 1/(11t) - 1 > 0
print("negative control theta=0, t=0.01: excess", 1 / (11 * 0.01) - 1, "> 0")
mp.mp.dps = 20
D = lambda w: P(w) / P(w ** 2)
S = lambda w: P(w) * P(w ** 4) / P(w ** 2) ** 2
# general minor-arc inequality |P(w)| <= P(r) exp(Re(w/(1-w)) - r/(1-r))
for w in [mp.mpc('0.3', '0.4'), mp.mpc('-0.9', '0.1'), mp.mpc('0.7', '-0.6')]:
    r = abs(w)
    lhs = abs(P(w)); rhs = P(r) * mp.e ** (mp.re(w / (1 - w)) - r / (1 - r))
    assert lhs <= rhs
    lhs = abs(D(w)); rhs = D(r) * mp.e ** (mp.re(w / (1 - w ** 2)) - r / (1 - r ** 2))
    assert lhs <= rhs
    lhs = abs(S(w)); rhs = S(r) * mp.e ** ((mp.re(w / (1 - w ** 2)) - r / (1 - r ** 2)) / 6)
    assert lhs <= rhs
print("general minor-arc inequalities for P, D, S at three points: ok")
mp.mp.dps = 50

# Layer 4: constant C A^{beta/2+1/4} / (2 sqrt pi) and Layer 5 asymptotics
def const(C, A, beta):
    return C * A ** (beta / 2 + mp.mpf(1) / 4) / (2 * mp.sqrt(pi))
cP = const(1 / mp.sqrt(2 * pi), pi ** 2 / 6, mp.mpf(1) / 2)
print("partitions: C A^(b/2+1/4)/(2 sqrt pi) =", mp.nstr(cP, 15), "; 1/(4 sqrt 3) =",
      mp.nstr(1 / (4 * mp.sqrt(3)), 15))
cD = const(1 / mp.sqrt(2), pi ** 2 / 12, 0)
print("distinct: constant =", mp.nstr(cD, 15), "; 1/(4 3^(1/4)) =", mp.nstr(1 / (4 * mp.mpf(3) ** 0.25), 15))
cS = const(1, pi ** 2 / 24, 0)
print("self-conjugate: constant =", mp.nstr(cS, 15), "; 1/(2 24^(1/4)) =",
      mp.nstr(1 / (2 * mp.mpf(24) ** 0.25), 15))
for n in [100, 1000, 10000]:
    hr = mp.e ** (pi * mp.sqrt(mp.mpf(2) * n / 3)) / (4 * n * mp.sqrt(3))
    dq = mp.e ** (pi * mp.sqrt(mp.mpf(n) / 3)) / (4 * mp.mpf(3) ** 0.25 * mp.mpf(n) ** 0.75)
    ds = mp.e ** (pi * mp.sqrt(mp.mpf(n) / 6)) / (2 * mp.mpf(24) ** 0.25 * mp.mpf(n) ** 0.75)
    print("n=%d: p/HR = %s, q/asym = %s, sc/asym = %s" % (n, mp.nstr(p[n] / hr, 8),
          mp.nstr(q[n] / dq, 8), mp.nstr(sc[n] / ds, 8)))
# negative control: 1/(4 n sqrt 2)
n = 10000
print("negative control 1/(4n sqrt2) at n=10000: ratio",
      mp.nstr(p[n] / (mp.e ** (pi * mp.sqrt(mp.mpf(2) * n / 3)) / (4 * n * mp.sqrt(2))), 8))
print("log p(n)/(pi sqrt(2n/3)) at n=10000:", mp.nstr(mp.log(p[n]) / (pi * mp.sqrt(mp.mpf(2) * n / 3)), 8))
print("p(10000)/p(9999) =", mp.nstr(mp.mpf(p[10000]) / p[9999], 10))

# Layer 4: normalized major-arc integral for partitions tends to sqrt(pi).  The integrand
# P(e^{-z}) e^{nz} is evaluated through the modular law (3.3), with P(e^{-4 pi^2/z}) near 1.
mp.mp.dps = 25
def Pmod(z):
    return (mp.sqrt(z / (2 * pi)) * mp.e ** (pi ** 2 / (6 * z) - z / 24)
            * P(mp.e ** (-4 * pi ** 2 / z)))
A = pi ** 2 / 6
for n in [100, 1000, 10000]:
    t = mp.sqrt(A / n)
    E = 2 * mp.sqrt(A * n)
    g = lambda th: Pmod(t + 1j * th) * mp.e ** (n * (t + 1j * th) - E)
    I = mp.quad(g, [-t, 0, t])
    norm = (1 / mp.sqrt(2 * pi)) * t / mp.sqrt(n)
    print("n=%d: major-arc integral / (C t^(b+1/2) n^(-1/2) e^(2 sqrt(An))) = %s (sqrt pi = %s)"
          % (n, mp.nstr(mp.re(I / norm), 10), mp.nstr(mp.sqrt(pi), 10)))
