from sympy import *
x,t,a=symbols('x t a')
N=8
def coeffs(gf,n):
    s=series(gf,t,0,n+1).removeO()
    return [simplify(s.coeff(t,k)*factorial(k)) for k in range(n+1)]
E=coeffs(2*exp(x*t)/(exp(t)+1),9)
print("E4(1/2)", E[4].subs(x,Rational(1,2)), "E_n(0)", [E[k].subs(x,0) for k in range(10)])
EN=[euler(k) for k in range(13)]
print("E4", EN[4], all(EN[n]==2**n*euler(n,Rational(1,2)) for n in range(13)))
print("Eval0 formula", all(euler(n,0)==-2*(2**(n+1)-1)*bernoulli(n+1)/(n+1) for n in range(13)))
B=coeffs((t/(exp(t)-1))**a*exp(x*t),2)
print("B^a", [expand(b) for b in B])
Ea=coeffs((2/(exp(t)+1))**a,3)
print("E^a(0)", [expand(e) for e in Ea])
Bm=lambda n: Rational(-1,2) if n==1 else bernoulli(n)
print("Eval0 formula (B1=-1/2)", all(euler(n,0)==-2*(2**(n+1)-1)*Bm(n+1)/(n+1) for n in range(13)))
