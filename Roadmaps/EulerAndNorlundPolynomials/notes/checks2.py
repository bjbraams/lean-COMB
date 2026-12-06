"""Exact checks for the Nörlund and higher-order Euler polynomials (sympy)."""
from sympy import (symbols, Rational as Q, binomial, factorial, bernoulli as symB, expand, series,
                   exp, Poly, harmonic, S, ff, rf, sech, prod, cancel, together)
from sympy.functions.combinatorial.numbers import stirling
x, t, a, b, y = symbols('x t a b y')
M = 8  # truncation order in t
ok = True
def check(name, cond):
    global ok
    print(('OK   ' if cond else 'FAIL ') + name); ok = ok and bool(cond)
def B(n): return Q(-1, 2) if n == 1 else symB(n)
def trunc(e): return expand(series(e, t, 0, M).removeO())
def mulT(p, q):
    r = expand(p*q); return sum(r.coeff(t, k)*t**k for k in range(M))
def gbinom(c, j):  # generalized binomial coefficient
    return expand(prod([c - i for i in range(j)]) / factorial(j)) if j > 0 else S(1)
def powser(u, c):   # (1+u)^c by the binomial series, u has zero constant term
    r, uj = S(0), S(1)
    for j in range(M):
        r += gbinom(c, j)*uj; uj = mulT(uj, u)
    return expand(sum(expand(r).coeff(t, k)*t**k for k in range(M)))
FB = trunc(t/(exp(t)-1)); FE = trunc(2/(exp(t)+1)); EXT = trunc(exp(x*t))
def BH(c):   # list of B_n^{(c)}(x), n < M
    s = mulT(powser(FB - 1, c), EXT); return [expand(s.coeff(t, n)*factorial(n)) for n in range(M)]
def EH(c):
    s = mulT(powser(FE - 1, c), EXT); return [expand(s.coeff(t, n)*factorial(n)) for n in range(M)]
Ba = BH(a)
def sub(e, **kw): return expand(e.subs(kw, simultaneous=True))
Bpoly = [expand(sum(binomial(n,k)*B(k)*x**(n-k) for k in range(n+1))) for n in range(M)]
check('B^(1)_n = B_n(x)', all(sub(Ba[n], a=1) == Bpoly[n] for n in range(M)))
check('B^(0)_n = x^n', all(sub(Ba[n], a=0) == x**n for n in range(M)))
check('B^(2)_n by ordinary square', BH(2) == [expand(trunc((t/(exp(t)-1))**2*exp(x*t)).coeff(t,n)*factorial(n)) for n in range(M)])
Bb = [sub(e, a=b, x=y) for e in Ba]
check('addition formula (13.7, Roman p. 94)', all(sub(Ba[n], a=a+b, x=x+y) ==
      expand(sum(binomial(n,k)*Ba[k]*Bb[n-k] for k in range(n+1))) for n in range(6)))
check('derivative (4.2.4)', all(expand(Ba[n].diff(x) - n*Ba[n-1]) == 0 for n in range(1, M)))
check('difference (4.2.6) B^(a)_n(x+1) - B^(a)_n(x) = n B^(a-1)_{n-1}(x)',
      all(expand(sub(Ba[n], x=x+1) - Ba[n] - n*sub(Ba[n-1], a=a-1)) == 0 for n in range(1, M)))
check('complementary argument B^(a)_n(-x) = (-1)^n B^(a)_n(x+a)',
      all(expand(sub(Ba[n], x=-x) - (-1)**n*sub(Ba[n], x=x+a)) == 0 for n in range(M)))
check('recurrence a B^(a+1)_n = (a-n)B^(a)_n + n(x-a)B^(a)_{n-1}',
      all(expand(a*sub(Ba[n], a=a+1) - (a-n)*Ba[n] - (n*(x-a)*Ba[n-1] if n else 0)) == 0 for n in range(M)))
check('closed form B^(n+1)_n(x) = (x-1)...(x-n) (13.7)',
      all(sub(Ba[n], a=n+1) == expand(prod([x-i for i in range(1, n+1)])) for n in range(M)))
check('Roman p. 96 B^(n)_{n-1}(x) = (x-1)_{n-1}', all(sub(Ba[n-1], a=n) == expand(ff(x-1, n-1)) for n in range(1, M+1)))
check('negative control: B^(n)_n(x) != (x-1)...(x-n) at n=1', sub(Ba[1], a=1) != x - 1)
nor = [sub(e, x=0) for e in Ba]
print('Norlund B_n^(a)(0):', nor[:4])
check('Norlund polynomial: degree n, leading coefficient (-1/2)^n',
      all(Poly(nor[n], a).degree() == n and Poly(nor[n], a).LC() == Q(-1,2)**n for n in range(M)))
check('negative integer order: C(n+k,k) B^(-k)_n(0) = S(n+k,k)',
      all(binomial(n+k,k)*sub(nor[n], a=-k) == stirling(n+k,k) for n in range(M) for k in range(6)))
check('Stirling first kind (Roman p. 99): (-1)^(n-m) c(n,m) = C(n-1,m-1) B^(n)_{n-m}(0)',
      all((-1)**(n-m)*stirling(n,m,kind=1) == binomial(n-1,m-1)*sub(nor[n-m], a=n)
          for n in range(1, M) for m in range(1, n+1)))
check('harmonic (Roman p. 100): H_n = (-1)^(n-1)/(n-1)! B^(n+1)_{n-1}(0)',
      all(harmonic(n) == S(-1)**(n-1)/factorial(n-1)*sub(nor[n-1], a=n+1) for n in range(1, M+1)))
check('Appell expansion at 0', all(expand(Ba[n] - sum(binomial(n,k)*nor[n-k]*x**k for k in range(n+1))) == 0
      for n in range(M)))
# B_n = sum (-1)^k C(n+1,k+1) B^(-k)_n(0) interpolation
check('interpolation f(1) = sum (-1)^k C(n+1,k+1) f(-k) for the Norlund polynomial',
      all(sub(nor[n], a=1) == sum((-1)**k*binomial(n+1,k+1)*sub(nor[n], a=-k) for k in range(n+1))
          for n in range(M)))
# higher-order Euler
Ea = EH(a)
E1 = [expand(trunc(2*exp(x*t)/(exp(t)+1)).coeff(t, n)*factorial(n)) for n in range(M)]
check('E^(1)_n = E_n(x)', all(sub(Ea[n], a=1) == E1[n] for n in range(M)))
check('E^(0)_n = x^n', all(sub(Ea[n], a=0) == x**n for n in range(M)))
check('E^(-1)_n = (x^n + (x+1)^n)/2', all(sub(Ea[n], a=-1) == expand((x**n + (x+1)**n)/2) for n in range(M)))
Eb = [sub(e, a=b, x=y) for e in Ea]
check('E addition (Roman p. 102)', all(sub(Ea[n], a=a+b, x=x+y) ==
      expand(sum(binomial(n,k)*Ea[k]*Eb[n-k] for k in range(n+1))) for n in range(6)))
check('E derivative (Roman p. 103)', all(expand(Ea[n].diff(x) - n*Ea[n-1]) == 0 for n in range(1, M)))
check('E difference (4.2.11) E^(a)(x+1) + E^(a)(x) = 2E^(a-1)(x)',
      all(expand(sub(Ea[n], x=x+1) + Ea[n] - 2*sub(Ea[n], a=a-1)) == 0 for n in range(M)))
check('E complementary argument (Roman p. 106)', all(expand(sub(Ea[n], x=-x) - (-1)**n*sub(Ea[n], x=x+a)) == 0
      for n in range(M)))
check('E^(a) degree n in a at x=0 has leading coefficient (-1/2)^n',
      all(Poly(sub(Ea[n], x=0), a).degree() == n and Poly(sub(Ea[n], x=0), a).LC() == Q(-1,2)**n for n in range(1, M)))
sech2 = trunc(sech(t)**2)
check('Euler numbers of order 2: 2^n E^(2)_n(1) = n! [t^n] sech^2 t',
      all(2**n*sub(Ea[n], a=2, x=1) == sech2.coeff(t, n)*factorial(n) for n in range(M)))

# printed values used in the README Checks
print('B^(a)_n(x), n<=3:', Ba[:4])
print('coefficients of F^(-1) = (e^t-1)/t:', [powser(FB - 1, -1).coeff(t, k) for k in range(4)])
print('coefficients of F^2:', [powser(FB - 1, 2).coeff(t, k) for k in range(4)])
print('B^(-1)_1(0) =', sub(nor[1], a=-1), ' B^(1)_1(0) =', sub(nor[1], a=1))
check('negative control: Norlund B_1^(x) = -x/2 is not B_1(x) = x - 1/2', nor[1] != Bpoly[1])
print('B^(2)_2(0) =', sub(nor[2], a=2), ' 2*B_2 =', 2*B(2), ' (a B_n is wrong)')
G = FE
print('coefficients of 2/(e^t+1):', [G.coeff(t, k) for k in range(5)])
check('(2/(e^t+1))(e^t+1) = 2', mulT(G, trunc(exp(t)+1)) == 2)
print('coefficients of 2/(e^{-t}+1) (wrong sign):', [trunc(2/(exp(-t)+1)).coeff(t, k) for k in range(3)])
print('coefficients of G^(-1):', [powser(FE - 1, -1).coeff(t, k) for k in range(4)])
print('E^(a)_n(0), n<=3:', [sub(e, x=0) for e in Ea[:4]])
print('E^(2)_n(0), n<=4:', [sub(e, a=2, x=0) for e in Ea[:5]])
print('E^(2)_2(0) vs the wrong guess 2 E_2(0):', sub(Ea[2], a=2, x=0), 2*sub(E1[2], x=0))
eps = trunc(2/(exp(t)+exp(-t)))
print('coefficients of sech t:', [eps.coeff(t, k) for k in range(7)])

# powers: Bernoulli/Euler-specific statements (5.1, 6.1)
Fa = powser(FB - 1, a); Ga = powser(FE - 1, a)
def neg(e): return expand(e.subs(t, -t))
check('F(-t)^a = e^{at} F(t)^a', expand(neg(Fa) - mulT(trunc(exp(a*t)), Fa)) == 0)
check('G(-t)^a = e^{at} G(t)^a', expand(neg(Ga) - mulT(trunc(exp(a*t)), Ga)) == 0)
check('X * F^(-1) = e^t - 1', expand(mulT(t*powser(FB - 1, -1), 1) - (trunc(exp(t)) - 1)) == 0)
check('negative control: F(-t) != F(t) (a = 1)', neg(FB) != FB)
G2 = powser(FE - 1, 2)
print('coefficients of G^2:', [G2.coeff(t, k) for k in range(4)], ' ordinary square:',
      [mulT(FE, FE).coeff(t, k) for k in range(4)])
print('coefficients of G(-t):', [neg(FE).coeff(t, k) for k in range(3)],
      ' of G^(-1):', [powser(FE - 1, -1).coeff(t, k) for k in range(3)])
print('ALL OK' if ok else 'SOME FAILED')
