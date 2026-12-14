"""4.2 negative control (pre-review F01): the exponent of n.

The normalized major-arc integral of 4.2 for P (A = pi^2/6, beta = 1/2) tends to sqrt(pi) with
n^(-beta/2-3/4); with n^(-beta/2-1/4) in its place the ratio tends to 0 like sqrt(pi) n^(-1/2).
Also records that the wider arc |theta| <= 2 t_n keeps the Gaussian limit (so the cone opening
is not a valid negative control).
Run: python3 -I check_majorarc_control.py > check_majorarc_control.out
"""
import mpmath as mp
mp.mp.dps = 25
pi = mp.pi

def P(z):
    return 1 / mp.nprod(lambda n: 1 - z ** n, [1, mp.inf])

def Pmod(z):
    return (mp.sqrt(z / (2 * pi)) * mp.e ** (pi ** 2 / (6 * z) - z / 24)
            * P(mp.e ** (-4 * pi ** 2 / z)))

A = pi ** 2 / 6
b = mp.mpf(1) / 2
C = 1 / mp.sqrt(2 * pi)
for n in [100, 1000, 10000]:
    t = mp.sqrt(A / n)
    E = 2 * mp.sqrt(A * n)
    g = lambda th: Pmod(t + 1j * th) * mp.e ** (n * (t + 1j * th) - E)
    I1 = mp.re(mp.quad(g, [-t, 0, t]))
    I2 = mp.re(mp.quad(g, [-2 * t, -t, 0, t, 2 * t]))
    right = C * A ** (b / 2 + mp.mpf(1) / 4) * mp.mpf(n) ** (-b / 2 - mp.mpf(3) / 4)
    wrong = C * A ** (b / 2 + mp.mpf(1) / 4) * mp.mpf(n) ** (-b / 2 - mp.mpf(1) / 4)
    print("n=%d: right %s, wrong exponent %s, sqrt(pi)/sqrt(n) %s, arc 2t_n %s"
          % (n, mp.nstr(I1 / right, 8), mp.nstr(I1 / wrong, 8),
             mp.nstr(mp.sqrt(pi / n), 8), mp.nstr(I2 / right, 8)))
