"""Exact checks for the EulerAndNorlundPolynomials roadmap (sympy, exact rationals)."""
from sympy import (symbols, Rational as Q, binomial, factorial, bernoulli as symB, expand,
                   series, exp, simplify, Poly, sech, cosh, prod, harmonic, S, sqrt, Symbol)
from sympy.functions.combinatorial.numbers import stirling
import itertools

x, t, a, b, y, h = symbols('x t a b y h')
N = 10
ok = True
def check(name, cond):
    global ok
    print(('OK   ' if cond else 'FAIL ') + name)
    ok = ok and bool(cond)

def B(n):  # Mathlib convention B_1 = -1/2
    return Q(-1, 2) if n == 1 else symB(n)
def Bp(n, X):  # Bernoulli polynomial sum_k C(n,k) B_k X^{n-k}
    return expand(sum(binomial(n, k) * B(k) * X**(n - k) for k in range(n + 1)))

# Euler polynomials by the recursion E_n = X^n - 1/2 sum_{k<n} C(n,k) E_k
E = []
for n in range(N + 3):
    E.append(expand(x**n - Q(1, 2) * sum(binomial(n, k) * E[k] for k in range(n))))
def Ep(n, X): return expand(E[n].subs(x, X))
print('E_0..E_5:', E[:6])
table = [1, x - Q(1,2), x**2 - x, x**3 - Q(3,2)*x**2 + Q(1,4), x**4 - 2*x**3 + x,
         x**5 - Q(5,2)*x**4 + Q(5,2)*x**2 - Q(1,2)]
check('DLMF Table 24.2.2 E_0..E_5', all(expand(E[i] - table[i]) == 0 for i in range(6)))
check('monic of degree n', all(Poly(E[n], x).degree() == n and Poly(E[n], x).LC() == 1
                               for n in range(N)))
# generating function 2 e^{xt}/(e^t+1)
gf = series(2 * exp(x*t) / (exp(t) + 1), t, 0, 9).removeO()
check('gf 24.2.8 up to t^8', all(expand(gf.coeff(t, n) * factorial(n) - E[n]) == 0
                                 for n in range(9)))
# zigzag numbers (CAC 2.4) and signed Euler numbers
Z = [1, 1]
for n in range(1, 2*N + 2):
    Z.append(sum(binomial(n, j) * Z[j] * Z[n - j] for j in range(1, n + 1, 2)))
print('zigzag 0..9:', Z[:10])
def En(n): return (-1)**(n//2) * Z[n] if n % 2 == 0 else 0
print('signed Euler 0..10:', [En(n) for n in range(11)])
sec = series(sech(t), t, 0, 13).removeO()
check('sech coefficients = signed Euler numbers (24.2.6), n<=12',
      all(sec.coeff(t, n) * factorial(n) == En(n) for n in range(13)))
check('negative control: zigzag(2) = 1 != -1 = E_2', Z[2] == 1 and En(2) == -1)
check('E_n = 2^n E_n(1/2) (24.2.9), n<=12', all(2**n * Ep(n, Q(1,2)) == En(n) for n in range(N+3)))
check('expansion about 1/2 (24.2.10)', all(expand(E[n] - sum(binomial(n,k)*Q(En(k),2**k)*(x-Q(1,2))**(n-k)
      for k in range(n+1))) == 0 for n in range(N)))
# product form: (sum E_n X^n/n!)(e^X + e^{-X}) = 2
ser = sum(Q(En(n), factorial(n)) * t**n for n in range(12))
prodser = series(ser * (exp(t) + exp(-t)), t, 0, 12).removeO()
check('(sum E_n t^n/n!)(e^t+e^-t) = 2 up to t^11', expand(prodser - 2) == 0)
check('24.5.4 sum C(2n,2k)E_2k = 0, 1<=n<=6', all(sum(binomial(2*n,2*k)*En(2*k) for k in range(n+1)) == 0
      for n in range(1, 7)))
check('24.5.4 at n=0 gives 1 (hypothesis n>=1 needed)', sum(binomial(0,0)*En(0) for k in range(1)) == 1)
check('24.5.5 sum C(n,k)2^k E_{n-k} + E_n = 2, n=0..10',
      all(sum(binomial(n,k)*2**k*En(n-k) for k in range(n+1)) + En(n) == 2 for n in range(11)))
check('sign (-1)^n E_2n > 0, n<=10', all((-1)**n * En(2*n) > 0 for n in range(11)))
# Appell and difference properties
check('derivative 24.4.35', all(expand(E[n].diff(x) - n*E[n-1]) == 0 for n in range(1, N)))
check('translation 24.4.13', all(expand(Ep(n, x + h) - sum(binomial(n,k)*E[k]*h**(n-k)
      for k in range(n+1))) == 0 for n in range(8)))
check('difference 24.4.2', all(expand(Ep(n, x+1) + E[n] - 2*x**n) == 0 for n in range(N)))
check('recurrence 24.5.2 (all n incl. 0)', all(expand(sum(binomial(n,k)*E[k] for k in range(n+1)) + E[n]
      - 2*x**n) == 0 for n in range(N)))
check('reflection 24.4.4', all(expand(Ep(n, 1 - x) - (-1)**n * E[n]) == 0 for n in range(N)))
check('24.4.6 (-1)^(n+1) E_n(-x) = E_n(x) - 2x^n', all(expand((-1)**(n+1)*Ep(n,-x) - E[n] + 2*x**n) == 0
      for n in range(N)))
check('E_n(0) = -E_n(1) for 1<=n', all(Ep(n,0) == -Ep(n,1) for n in range(1, N)))
check('negative control n=0: E_0(0)=1, -E_0(1)=-1', Ep(0,0) == 1 and -Ep(0,1) == -1)
check('E_2n(0) = 0 for n>=1', all(Ep(2*n, 0) == 0 for n in range(1, 6)))
print('E_n(0), n=0..9:', [Ep(n, 0) for n in range(10)])
# alternating power sums
def alt(n, m, start): return sum((-1)**(m-k) * S(k)**n for k in range(start, m+1))
check('2 sum_{k=0}^m (-1)^(m-k) k^n = E_n(m+1) + (-1)^m E_n(0), all n,m<=7',
      all(2*alt(n, m, 0) == Ep(n, m+1) + (-1)**m * Ep(n, 0) for n in range(8) for m in range(8)))
check('DLMF 24.4.8 form (k from 1) for n>=1', all(2*alt(n, m, 1) == Ep(n, m+1) + (-1)**m * Ep(n, 0)
      for n in range(1, 8) for m in range(1, 8)))
check('negative control: 24.4.8 form at n=0,m=1 fails (1 vs 0)', 2*alt(0,1,1) == 2 and Ep(0,2) - Ep(0,0) == 0)
# multiplication theorems
def mult_odd(n, m): return expand(Ep(n, m*x) - S(m)**n * sum((-1)**k * Ep(n, x + Q(k, m)) for k in range(m)))
check('24.4.20 odd m=1,3,5', all(mult_odd(n, m) == 0 for n in range(7) for m in (1, 3, 5)))
check('negative control: odd formula fails at m=2, n=0', mult_odd(0, 2) != 0)
def mult_even(n, m): return expand(Ep(n, m*x) + 2*S(m)**n/(n+1) * sum((-1)**k * Bp(n+1, x + Q(k, m))
                                  for k in range(m)))
check('24.4.19 even m=2,4,6', all(mult_even(n, m) == 0 for n in range(7) for m in (2, 4, 6)))
# quadratic sums
check('24.14.3', all(expand(sum(binomial(n,k)*Ep(k,h)*Ep(n-k,x) for k in range(n+1))
      - 2*(Ep(n+1, x+h) - (x+h-1)*Ep(n, x+h))) == 0 for n in range(7)))
check('24.14.4 sum C(n,k)E_kE_{n-k} = -2^{n+1}E_{n+1}(0)', all(sum(binomial(n,k)*En(k)*En(n-k)
      for k in range(n+1)) == -2**(n+1)*Ep(n+1, 0) for n in range(10)))
check('24.14.4 second form -2^{n+2}(1-2^{n+2})B_{n+2}/(n+2)', all(-2**(n+1)*Ep(n+1,0) ==
      -2**(n+2)*(1-2**(n+2))*B(n+2)/(n+2) for n in range(10)))
# Sheffer generating function f(t) e^{xt} with f = sum E_n(0) t^n/n!
f = sum(Ep(n,0)*t**n/factorial(n) for n in range(9))
check('Sheffer: sum E_n(x) t^n/n! = f(t) e^{xt}', all(expand(series(f*exp(x*t),t,0,9).removeO().coeff(t,n)
      *factorial(n) - E[n]) == 0 for n in range(9)))
# three-term recurrence test (non-orthogonality)
al, be = {}, {}
p = E
res = []
# x p_n = p_{n+1} + alpha_n p_n + beta_n p_{n-1}
al[0] = expand(x*p[0] - p[1]); res.append(('alpha0', al[0]))
for n in range(1, 4):
    r = expand(x*p[n] - p[n+1])
    al[n] = Poly(r, x).coeff_monomial(x**n)
    r2 = expand(r - al[n]*p[n])
    be[n] = Poly(r2, x).coeff_monomial(x**(n-1))
    r3 = expand(r2 - be[n]*p[n-1])
    res.append((n, al[n], be[n], r3))
print('three-term attempt:', res)
check('non-orthogonality: x E_3 - E_4 - a_3 E_3 - b_3 E_2 leaves constant -1/8', res[-1][3] == Q(-1,8))
check('E_5 = (x-1/2)(x^2-x-1)^2 (24.12(iv))', expand(E[5] - (x-Q(1,2))*(x**2-x-1)**2) == 0)
# Bernoulli relations
check('24.4.23 E_{n}(x) = 2^{n+1}/(n+1)(B_{n+1}((x+1)/2)-B_{n+1}(x/2))', all(expand(E[n] - Q(2**(n+1), n+1)*
      (Bp(n+1,(x+1)/2) - Bp(n+1, x/2))) == 0 for n in range(N)))
check('24.4.22 E_n(x) = 2/(n+1)(B_{n+1}(x) - 2^{n+1}B_{n+1}(x/2))', all(expand(E[n] - Q(2, n+1)*
      (Bp(n+1,x) - 2**(n+1)*Bp(n+1, x/2))) == 0 for n in range(N)))
check('24.4.14 E_n(x) = 2/(n+1) sum C(n+1,k)(1-2^k)B_k x^{n+1-k}', all(expand(E[n] - Q(2,n+1)*
      sum(binomial(n+1,k)*(1-2**k)*B(k)*x**(n+1-k) for k in range(n+2))) == 0 for n in range(N)))
check('24.4.26 E_n(0) = -2(2^{n+1}-1)B_{n+1}/(n+1), all n', all(Ep(n,0) == -2*(2**(n+1)-1)*B(n+1)/(n+1)
      for n in range(N+2)))
check('negative control: with B_1=+1/2 the n=0 case gives -1', -2*(2-1)*Q(1,2)/1 == -1)
check('Genocchi 24.15.2: 2(1-2^n)B_n = n E_{n-1}(0), n>=1', all(2*(1-2**n)*B(n) == n*Ep(n-1,0)
      for n in range(1, 12)))
check('tangent: 2^{2k+1} E_{2k+1}(0) = (-1)^{k+1} zigzag(2k+1)', all(2**(2*k+1)*Ep(2*k+1,0) ==
      (-1)**(k+1)*Z[2*k+1] for k in range(5)))
check('CAC 2.4 tangent-Bernoulli formula', all(Z[2*n+1] == (-1)**n*2**(2*n+2)*(2**(2*n+2)-1)*B(2*n+2)/(2*n+2)
      for n in range(5)))
check('24.4.31 B_n(1/4) = -(1-2^{1-n})B_n/2^n - n E_{n-1}/4^n, n>=1', all(Bp(n,Q(1,4)) ==
      -(1-S(2)**(1-n))*B(n)/2**n - n*En(n-1)/S(4)**n for n in range(1, 14)))
check('B_{2n+1}(1/4) = -(2n+1)E_2n/2^{4n+2}, n>=0', all(Bp(2*n+1,Q(1,4)) == -(2*n+1)*En(2*n)/S(2)**(4*n+2)
      for n in range(6)))
check('24.4.17 E_2n = 1 - sum C(2n,2k-1) 2^2k (2^2k-1) B_2k/(2k)', all(En(2*n) == 1 - sum(binomial(2*n,2*k-1)*
      2**(2*k)*(2**(2*k)-1)*B(2*k)/(2*k) for k in range(1,n+1)) for n in range(8)))
check('24.4.15 B_2n = 2n/(2^2n(2^2n-1)) sum C(2n-1,2k)E_2k, n>=1', all(B(2*n) == Q(2*n, 2**(2*n)*(2**(2*n)-1))*
      sum(binomial(2*n-1,2*k)*En(2*k) for k in range(n)) for n in range(1, 7)))
check('E_{2n-1}(0) = -2^{1-2n} sum C(2n-1,2k)E_2k', all(Ep(2*n-1,0) == -S(2)**(1-2*n)*sum(binomial(2*n-1,2*k)*En(2*k)
      for k in range(n)) for n in range(1, 7)))
# Stirling
check('13.6 / 24.15.6 B_n = sum (-1)^k k!/(k+1) S(n,k), n<=12', all(B(n) == sum((-1)**k*factorial(k)*Q(1,k+1)*
      stirling(n,k) for k in range(n+1)) for n in range(13)))
check('negative control 13.6 with B_1 = +1/2 fails at n=1', sum((-1)**k*factorial(k)*Q(1,k+1)*stirling(1,k)
      for k in range(2)) == Q(-1,2))
check('24.15.7 B_n = sum (-1)^k C(n+1,k+1) S(n+k,k)/C(n+k,k)', all(B(n) == sum((-1)**k*binomial(n+1,k+1)*
      stirling(n+k,k)/binomial(n+k,k) for k in range(n+1)) for n in range(12)))
check('24.15.8 sum c(n+1,k+1) B_k = n!/(n+1) (unsigned first kind)', all(sum(stirling(n+1,k+1,kind=1)*B(k)
      for k in range(n+1)) == factorial(n)/(n+1) for n in range(12)))
check('24.15.8 DLMF signed form', all(sum((-1)**(n+k)*stirling(n+1,k+1,kind=1,signed=True)*B(k)
      for k in range(n+1)) == factorial(n)/(n+1) for n in range(12)))
print('ALL OK' if ok else 'SOME FAILED')
