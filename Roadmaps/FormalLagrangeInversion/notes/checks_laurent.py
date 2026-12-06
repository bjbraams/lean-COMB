"""Checks of the Laurent forms of Lagrange inversion (README 4.4, 4.5).
Run: python3 checks_laurent.py"""
import sympy as sp
x = sp.symbols('x')

def coeff(expr, n, order=12):
    s = sp.series(expr, x, 0, order).removeO()
    return sp.expand(s).coeff(x, n)

def report(name, ok):
    print(("OK  " if ok else "FAIL"), name)

# 4.4: phi(0) a unit; for every integer n and Laurent H: n [x^n] H(f) = [x^(n-1)] H' phi^n
cases = [
    (1 + x, x / (1 - x), "phi = 1+x, f = x/(1-x)"),
    ((1 + x) ** 2, (1 - 2 * x - sp.sqrt(1 - 4 * x)) / (2 * x), "phi = (1+x)^2, f = C(x)-1"),
    (2 + x, None, "phi = 2+x"),
]
H = x ** -2 + 3 * x ** -1 + 1 - x + 5 * x ** 3
for phi, f, name in cases:
    if f is None:
        # f = x(2+f) -> f = 2x/(1-x)
        f = 2 * x / (1 - x)
        assert sp.simplify(f - x * phi.subs(x, f)) == 0
    assert sp.simplify(f - x * phi.subs(x, f)) == 0
    ok = True
    for n in range(-4, 7):
        lhs = n * coeff(H.subs(x, f), n)
        rhs = coeff(sp.diff(H, x) * phi ** n, n - 1)
        ok = ok and sp.simplify(lhs - rhs) == 0
    report(f"Laurent H, all n in [-4,6]: {name}", ok)
    # integer powers k in Z, n in Z: n [x^n] f^k = k [x^(n-k)] phi^n
    ok = True
    for k in range(-3, 4):
        for n in range(-3, 6):
            lhs = n * coeff(f ** k, n)
            rhs = k * coeff(phi ** n, n - k)
            ok = ok and sp.simplify(lhs - rhs) == 0
    report(f"integer powers k, n in Z: {name}", ok)

# negative control: phi(0) = 0, phi = x: f = 0, f^(-1) undefined -- the unit hypothesis is needed
# for integer powers. phi(0) = 0 makes f = 0, not a Laurent unit.

# 4.5: residue form. g = x - x^2, gbar = (1 - sqrt(1-4x))/2.
g = x - x ** 2
gbar = (1 - sp.sqrt(1 - 4 * x)) / 2
assert sp.simplify(g.subs(x, gbar) - x) == 0
ok = True
for n in range(-4, 7):
    lhs = n * coeff(H.subs(x, gbar), n)
    rhs = coeff(sp.diff(H, x) * g ** (-n), -1, 14)
    ok = ok and sp.simplify(lhs - rhs) == 0
report("residue form n[x^n]H(gbar) = res(H' g^-n), g = x - x^2, n in [-4,6]", ok)
# g with [x^1] g = 3
g = 3 * x + x ** 2
gbar = (-3 + sp.sqrt(9 + 4 * x)) / 2
assert sp.simplify(g.subs(x, gbar) - x) == 0
ok = True
for n in range(-3, 6):
    lhs = n * coeff(H.subs(x, gbar), n)
    rhs = coeff(sp.diff(H, x) * g ** (-n), -1, 14)
    ok = ok and sp.simplify(lhs - rhs) == 0
report("residue form, g = 3x + x^2, n in [-3,5]", ok)
# n = 0: both sides 0 (res of a derivative)
report("n = 0: res(H') = 0", coeff(sp.diff(H, x), -1) == 0)
