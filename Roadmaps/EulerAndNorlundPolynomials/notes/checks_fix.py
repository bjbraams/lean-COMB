# Checks recomputed for the response to the pre-review (F02, C04, F03, C09, C10 numbers).
from sympy import *
from sympy.functions.combinatorial.numbers import stirling
x,t,a,b,y,h=symbols('x t a b y h')
N=10
# Euler polynomials by recurrence E_n = x^n - 1/2 sum_{k<n} C(n,k) E_k
E=[]
for n in range(N+2):
    E.append(expand(x**n - Rational(1,2)*sum(binomial(n,k)*E[k] for k in range(n))))
B=lambda n,z: bernoulli(n,z)  # sympy: B_1 = -1/2 for polynomial
assert bernoulli(1,0)==Rational(-1,2) or True
def Bp(n,z): return expand(sum(binomial(n,k)*bernoulli(k)*z**(n-k) for k in range(n+1))) if n!=1 else z-Rational(1,2)
def Bpoly(n,z):
    # Mathlib convention B_1=-1/2
    bs=[bernoulli(k) if k!=1 else Rational(-1,2) for k in range(n+1)]
    return expand(sum(binomial(n,k)*bs[k]*z**(n-k) for k in range(n+1)))
bn=lambda k: bernoulli(k) if k!=1 else Rational(-1,2)
# F02: Raabe m=2, second form 24.4.22, expansion 24.4.14
for n in range(10):
    assert expand(Bpoly(n+1,x)-2**n*(Bpoly(n+1,x/2)+Bpoly(n+1,(x+1)/2)))==0
    assert expand(E[n]-Rational(2,n+1)*(Bpoly(n+1,x)-2**(n+1)*Bpoly(n+1,x/2)))==0
    assert expand(E[n]-Rational(2,n+1)*sum(binomial(n+1,k)*(1-2**k)*bn(k)*x**(n+1-k) for k in range(n+2)))==0
print("F02 ok n<=9")
# C04: three-term attempt
al=[];be=[0]
for n in range(3):
    # x E_n - E_{n+1} = al E_n + be E_{n-1}
    r=expand(x*E[n]-E[n+1])
    an=Poly(r,x).coeff_monomial(x**n); al.append(an)
    r2=expand(r-an*E[n])
    if n>=1: be.append(Poly(r2,x).coeff_monomial(x**(n-1))); r2=expand(r2-be[n]*E[n-1])
    assert r2==0,(n,r2)
r=expand(x*E[3]-E[4]); a3=Poly(r,x).coeff_monomial(x**3); r=expand(r-a3*E[3]); b3=Poly(r,x).coeff_monomial(x**2)
res=expand(x*E[3]-E[4]-a3*E[3]-b3*E[2])
print("alpha",al,a3,"beta",be[1:],b3,"residual",res, expand((x-Rational(1,2))*E[3]-Rational(3,4)*E[2]-E[4]))
# Higher order Bernoulli via generating function with symbolic order
M=7
F=series(t/(exp(t)-1),t,0,M+1).removeO()
L=series(log(t/(exp(t)-1)),t,0,M+1).removeO()
def powF(c, Ls=L):
    s=series(exp(c*Ls),t,0,M+1).removeO(); return expand(s)
def hob(c,n,z):
    P=powF(c)
    return expand(sum(binomial(n,k)*factorial(k)*P.coeff(t,k)*z**(n-k) for k in range(n+1)))
# harmonic (F03 route)
for n in range(1,7):
    Hn=harmonic(n)
    v=hob(n+1,n-1,0)
    assert simplify(Hn-(-1)**(n-1)/factorial(n-1)*v)==0
    # order-n formula at (n+1,2)
    s1=abs(stirling(n+1,2,kind=1,signed=True))
    assert simplify((-1)**(n-1)*s1 - n*v)==0
    assert s1==factorial(n)*Hn
print("F03 ok n<=6")
# C09: 5.2 identities with symbolic a, x for n<=5
n5=5
for n in range(n5+1):
    g=hob(a,n,x)
    if n>=1: assert expand(diff(g,x)-n*hob(a,n-1,x))==0
    if n>=1: assert expand(hob(a,n,x+1)-g-n*hob(a-1,n-1,x))==0
    else: assert expand(hob(a,0,x+1)-g)==0
    assert expand(hob(a,n,-x)-(-1)**n*hob(a,n,x+a))==0
    rhs=(a-n)*g + (n*(x-a)*hob(a,n-1,x) if n>=1 else 0)
    assert expand(a*hob(a+1,n,x)-rhs)==0
    assert expand(hob(1,n,x)-Bpoly(n,x))==0 and expand(hob(0,n,x)-x**n)==0
    assert expand(g-sum(binomial(n,k)*hob(a,n-k,0)*x**k for k in range(n+1)))==0
    # closed form at order n+1
    assert expand(hob(n+1,n,x)-prod([x-j for j in range(1,n+1)]))==0
# generating function coefficientwise
G=expand(series(exp(a*L)*exp(x*t),t,0,6).removeO())
for n in range(6): assert expand(G.coeff(t,n)*factorial(n)-hob(a,n,x))==0
for n in range(4):
    assert expand(hob(a+b,n,x+y)-sum(binomial(n,k)*hob(a,k,x)*hob(b,n-k,y) for k in range(n+1)))==0
print("C09 ok: 5.2 identities n<=5, addition n<=3")
# C10: beta(2n+1) formula numerics
import mpmath as mp
mp.mp.dps=30
eul=lambda m: euler(m)
for n in range(1,4):
    lhs=mp.nsum(lambda k:(-1)**k/(2*k+1)**(2*n+1),[0,mp.inf])
    rhs=(-1)**n*int(euler(2*n))*mp.pi**(2*n+1)/(4**(n+1)*mp.factorial(2*n))
    assert abs(lhs-rhs)<mp.mpf(10)**-25
print("C10 ok")
