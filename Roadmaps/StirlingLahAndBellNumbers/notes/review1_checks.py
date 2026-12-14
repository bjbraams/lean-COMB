# C03: X^n = sum_k (-1)^(n-k) S(n,k) X^(k rising), n <= 8, over Z; and 3.1 counting forms on Fin n, n <= 5
from sympy import symbols, expand, rf, ff
from itertools import permutations
from functools import lru_cache
x,y=symbols('x y')
@lru_cache(None)
def S(n,k):
    if n==0: return 1 if k==0 else 0
    if k==0: return 0
    return k*S(n-1,k)+S(n-1,k-1)
@lru_cache(None)
def c(n,k):
    if n==0: return 1 if k==0 else 0
    if k==0: return 0
    return (n-1)*c(n-1,k)+c(n-1,k-1)
for n in range(9):
    assert expand(sum((-1)**(n-k)*S(n,k)*rf(x,k) for k in range(n+1))-x**n)==0
    assert expand(sum(S(n,k)*ff(x,k) for k in range(n+1))-x**n)==0
print('rising and falling expansions hold for n <= 8')
# n=2 negative control: unsigned rising
print('n=2 unsigned rising:', expand(sum(S(2,k)*rf(x,k) for k in range(3))))
def cyc(p):
    seen=set(); m=0
    for i in range(len(p)):
        if i not in seen:
            m+=1; j=i
            while j not in seen: seen.add(j); j=p[j]
    return m
def sgn(p): return (-1)**(len(p)-cyc(p))
for n in range(6):
    cnt=[0]*(n+1); sg=[0]*(n+1)
    for p in permutations(range(n)):
        k=cyc(p); cnt[k]+=1
        # sign by inversions, independent of the formula
        inv=sum(1 for i in range(n) for j in range(i+1,n) if p[i]>p[j])
        assert (-1)**inv==sgn(p)
        sg[k]+=(-1)**inv
    assert cnt==[c(n,k) for k in range(n+1)]
    assert sg==[(-1)**(n-k)*c(n,k) for k in range(n+1)]
    assert expand(sum(cnt[k]*y**k for k in range(n+1))-rf(y,n))==0
print('count by cycles = [n k], sign = (-1)^(n-c), signed counts = s(n,k), sum y^c = y^(n rising): n <= 5')
