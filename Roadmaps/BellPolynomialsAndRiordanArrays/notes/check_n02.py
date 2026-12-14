# Checks added for pre-review N02: riordanAction and toExpMatrix.
import sympy as sp
t = sp.symbols('t')
N = 8
def ser(e, n=N): return sp.series(e, t, 0, n).removeO()
def co(e, n): return sp.expand(ser(e, n + 2)).coeff(t, n)
# riordanAction: d -> d(h)
d = 1/(1 - t); h = t + t**2
print('action Fib', [co(d.subs(t, h), n) for n in range(7)])
g = t + t**3; d2 = 1 + t + t**2
dg_h = sp.expand(d2.subs(t, g).subs(t, h)); dh_g = sp.expand(d2.subs(t, h).subs(t, g))
print('d(g(h))', [co(dg_h, n) for n in range(6)], 'd(h(g))', [co(dh_g, n) for n in range(6)])
# exponential matrices
def E(dd, hh, n, k): return sp.factorial(n) / sp.factorial(k) * co(dd * hh**k, n)
x = (1 + t, t + t**2); y = (1 - t, t + t**3)
prod = (x[0] * y[0].subs(t, x[1]), y[1].subs(t, x[1]))
for (n, k) in [(3, 1), (4, 2), (4, 1)]:
    lhs = sum(E(*x, n, j) * E(*y, j, k) for j in range(n + 1))
    print('expmul', n, k, lhs, E(*prod, n, k))
    wrong = (x[0] * y[0].subs(t, x[1]), x[1].subs(t, y[1]))
    print('  wrong order', E(*wrong, n, k))
# recover h from columns 0 and 1 of [d, h] with d = 2 + t, h = t + t^2
dd, hh = 2 + t, t + t**2
col0 = [E(dd, hh, n, 0) for n in range(6)]; col1 = [E(dd, hh, n, 1) for n in range(6)]
print('col0', col0, 'col1', col1)
egf0 = sum(c * t**n / sp.factorial(n) for n, c in enumerate(col0))
egf1 = sum(c * t**n / sp.factorial(n) for n, c in enumerate(col1))
print('egf0', sp.expand(egf0), 'egf1', sp.expand(egf1), 'ratio', ser(egf1 / egf0, 6))
