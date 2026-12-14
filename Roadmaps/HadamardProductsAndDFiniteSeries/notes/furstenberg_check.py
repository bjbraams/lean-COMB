"""Check [Me, Prop. 3.8]: f = diag(y^2 P_Y(xy, y) / P(xy, y)) for two examples."""
import sympy as sp
x, y, X, Y = sp.symbols('x y X Y')
N = 8
def diag(expr):
    # expand as power series in x and y (denominator has unit-like factor after cancelling)
    e = sp.cancel(expr)
    num, den = sp.fraction(e)
    s = sp.series(sp.series(e, x, 0, N + 1).removeO(), y, 0, N + 1).removeO()
    s = sp.expand(s)
    return [s.coeff(x, n).coeff(y, n) for n in range(N)]
def check(P, fser):
    PY = sp.diff(P, Y)
    R = y**2 * PY.subs({X: x*y, Y: y}) / P.subs({X: x*y, Y: y})
    d = diag(R)
    f = [sp.expand(fser).coeff(X, n) if n else fser.subs(X, 0) for n in range(N)]
    print(d, f, d == f)
check((1 - X)*Y - X, sp.series(X/(1 - X), X, 0, N).removeO())
C = sum(sp.catalan(n)*X**n for n in range(N + 2))
check(X*(Y + 1)**2 - (Y + 1) + 1, sp.expand(C - 1))
