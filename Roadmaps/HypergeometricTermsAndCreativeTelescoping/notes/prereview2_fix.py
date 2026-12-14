# Recomputes the numbers added in answer to the second pre-review.
from sympy import symbols, expand, Poly, Rational, factorial, binomial
X, n, k = symbols('X n k')
def gop(a, b, x):
    return expand(a*x.subs(X, X+1) - b.subs(X, X-1)*x)
# gosperDegreeBound control
a, b, x = X, X+3, X**2+X+1
print("gosperOp X (X+3) (X^2+X+1) =", gop(a, b, x))
A = Poly(a, X).all_coeffs()[1]; B = Poly(expand(b.subs(X, X-1)), X).all_coeffs()[1]
print("A, B, B-A, A-B =", A, B, B-A, A-B)
print("kernel X(X+1):", gop(a, b, X*(X+1)))
# second coefficient control
f = X**3+2*X**2+5
print("coeff X^2 of f(X+3):", Poly(expand(f.subs(X, X+3)), X).coeff_monomial(X**2),
      " d r version:", 2+3*3, " (d-1) r version:", 2+2*3)
# linearForm / evalNK
lf = lambda a_, b_, c_: a_*n + b_*k + c_
print("linearForm (2,3,5) at (1,-1):", lf(2,3,5).subs({n:1,k:-1}))
print("evalNK 2 (-1) (n-k):", (n-k).subs({n:2,k:-1}), " swapped:", (n-k).subs({n:-1,k:2}))
print("evalNK 0 (-2) (k^2):", (k**2).subs({n:0,k:-2}))
print("evalNK 2 (-1) (nk+1):", (n*k+1).subs({n:2,k:-1}))
# weights
def w(num, den, i): return sum(abs(t[i]) for t in num)+sum(abs(t[i]) for t in den)
def ws(num, den, i): return sum(t[i] for t in num)+sum(t[i] for t in den)
print("n!/(k-n)!: nWeight", w([(1,0,0)],[(-1,1,0)],0), "signed", ws([(1,0,0)],[(-1,1,0)],0),
      "kWeight", w([(1,0,0)],[(-1,1,0)],1))
print("binomial: nWeight", w([(1,0,0)],[(0,1,0),(1,-1,0)],0), "kWeight", w([(1,0,0)],[(0,1,0),(1,-1,0)],1))
# GP form of (X+1)/1 and non-monic variant
p, q = 1, X+1
for (a_, b_, c_) in [(X+1, 1, 1), (X+1, 1, 2)]:
    print("identity q b c - p a c(X+1) for", (a_, b_, c_), ":", expand(q*b_*c_ - p*a_*c_.subs(X, X+1) if hasattr(c_, 'subs') else q*b_*c_ - p*a_*c_))
# char-ell witness: n^l - n, k^l - k vanish on lattice mod l
l = 5
print("char 5 witness vanishes:", all(((nn**l-nn) % l == 0) and ((kk**l-kk) % l == 0)
      for nn in range(0, 20) for kk in range(-10, 10)))
