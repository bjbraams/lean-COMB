# Numbers for the Checks added or rewritten in answer to the pre-review (N02, N04, N01).
import sympy as sp
X, Y, n, k, l = sp.symbols('X Y n k l')
P = lambda e: sp.Poly(sp.expand(e), X)
# 2.1 second coefficient: f = X^3 + 2X^2 + 5, r = 3
f = X**3 + 2*X**2 + 5
print("coeff X^2 of f(X+3):", P(f.subs(X, X + 3)).coeff_monomial(X**2), "formula", 2 + 3*3*1)
print("constant f = 7, r = 3: coeff 0 of f(X+3):", P(sp.Integer(7) + 0*X).coeff_monomial(1))
# 2.1 IsGosperForm: q/p = (X+3)/(X(X+1))
p, q = X*(X + 1), X + 3
def gform(a, b, c):
    ident = sp.expand(q*b*c - p*a*c.subs(X, X + 1)) == 0
    bad = [h for h in range(0, 51) if sp.degree(sp.gcd(a, b.subs(X, X + h)), X) > 0]
    return ident, bad
print("PWZ form (1, X, (X+1)(X+2)):", gform(sp.Integer(1), X, (X + 1)*(X + 2)))
print("non-form (X+3, X(X+1), 1):", gform(X + 3, X*(X + 1), sp.Integer(1)))
print("non-form without c != 0, (1, 1, 0): identity", gform(sp.Integer(1), sp.Integer(1), sp.Integer(0))[0])
# 3.5 explicit instances of gosperOp
G = lambda a, b, x: sp.expand(a*x.subs(X, X + 1) - b.subs(X, X - 1)*x)
print("Case 1: a=X^2, b=X, x=X+1 -> c =", G(X**2, X, X + 1))
print("Case 2: a=X+1, b=X+3, x=X^2 -> c =", G(X + 1, X + 3, X**2))
print("Case 2: a=X+1, b=X+3, x=X -> c =", G(X + 1, X + 3, X))
print("Ex 5.4.1: a=X, b=X+2, x=C X - 1 -> c =", sp.simplify(G(X, X + 2, sp.Symbol('C')*X - 1)))
print("Ex 5.4.1 kernel: x = X ->", G(X, X + 2, X))
# 4.1 polyShift
ps = lambda e, s, t: sp.expand(e.subs({n: n + s, k: k + t}, simultaneous=True))
print("polyShift 1 0 (n k) =", ps(n*k, 1, 0), "; polyShift 0 0 (n k) =", ps(n*k, 0, 0))
print("polyShift 1 0 n =", ps(n, 1, 0), "; polyShift 2 (-1) (n^2 + k) =", ps(n**2 + k, 2, -1))
# 4.3 factorialRatio
fr = lambda L, d: sp.rf(L + 1, d) if d >= 0 else 1/sp.rf(L + d + 1, -d)
print("fr(l,-1) =", sp.simplify(fr(l, -1)), "; fr(l,2) =", sp.factor(fr(l, 2)))
print("fr(l,3) == fr(l,-2) fr(l-2,5):", sp.simplify(fr(l, 3) - fr(l, -2)*fr(l - 2, 5)) == 0)
