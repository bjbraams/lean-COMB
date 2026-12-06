"""Numerical checks (mpmath, 50 digits) of the Fourier series, beta values and asymptotics."""
import mpmath as mp
from fractions import Fraction as F
from math import comb, factorial
mp.mp.dps = 50
# Euler polynomials over Q by recursion
N = 14
E = []  # coefficient lists, E[n][j] = coeff of x^j
for n in range(N):
    c = [F(0)]*(n+1); c[n] = F(1)
    for k in range(n):
        for j, v in enumerate(E[k]):
            c[j] -= F(1, 2)*comb(n, k)*v
    E.append(c)
def ev(n, X): return sum(mp.mpf(v.numerator)/v.denominator * X**j for j, v in enumerate(E[n]))
def Enum(n): return 2**n * ev(n, mp.mpf(1)/2)
def oddsum(s, x, kind):  # sum_{k>=0} trig((2k+1) pi x)/(2k+1)^s via polylog
    z = mp.expj(mp.pi*x)
    v = (mp.polylog(s, z) - mp.polylog(s, -z))/2
    return v.imag if kind == 'sin' else v.real
worst = mp.mpf(0)
for n in (1, 2, 3):
    for x in (mp.mpf(0), mp.mpf(1)/7, mp.mpf(1)/4, mp.mpf(1)/2, mp.mpf(5)/6, mp.mpf(1)):
        lhs = oddsum(2*n+1, x, 'sin'); rhs = (-1)**n*mp.pi**(2*n+1)/(4*factorial(2*n))*ev(2*n, x)
        lhs2 = oddsum(2*n, x, 'cos'); rhs2 = (-1)**n*mp.pi**(2*n)/(4*factorial(2*n-1))*ev(2*n-1, x)
        worst = max(worst, abs(lhs-rhs), abs(lhs2-rhs2))
print('24.8.4/24.8.5, n=1,2,3, x in {0,1/7,1/4,1/2,5/6,1}: max |error| =', mp.nstr(worst, 5))
x = mp.mpf(3)/2
print('negative control x=3/2, n=1: series', mp.nstr(oddsum(3, x, 'sin'), 20),
      ' formula', mp.nstr(-mp.pi**3/8*ev(2, x), 20))
for n in range(5):
    beta = mp.nsum(lambda k: (-1)**int(k)/(2*k+1)**(2*n+1), [0, mp.inf]) if n else mp.pi/4
    form = (-1)**n*Enum(2*n)*mp.pi**(2*n+1)/(4**(n+1)*factorial(2*n))
    print(f'beta({2*n+1}) =', mp.nstr(beta, 25), ' formula', mp.nstr(form, 25), ' diff', mp.nstr(beta-form, 3))
print('beta(1) partial sums at N=10^4:', mp.nstr(mp.fsum((-1)**k/mp.mpf(2*k+1) for k in range(10**4)), 12),
      ' pi/4 =', mp.nstr(mp.pi/4, 12))
for n in (1, 2, 3):
    lam = (1 - mp.mpf(2)**(-2*n))*mp.zeta(2*n)
    form = (-1)**n*mp.pi**(2*n)*ev(2*n-1, 0)/(4*factorial(2*n-1))
    print(f'sum 1/(2k+1)^{2*n} =', mp.nstr(lam, 25), ' formula', mp.nstr(form, 25))
for n in (1, 2, 5, 10, 20):
    r = (-1)**n*Enum(2*n)*mp.pi**(2*n+1)/(2**(2*n+2)*factorial(2*n)) if 2*n < N else None
    if r is not None: print(f'ratio (24.11.3) at n={n}:', mp.nstr(r, 20), ' 1-3^-(2n+1) =', mp.nstr(1-mp.mpf(3)**(-(2*n+1)), 20))
