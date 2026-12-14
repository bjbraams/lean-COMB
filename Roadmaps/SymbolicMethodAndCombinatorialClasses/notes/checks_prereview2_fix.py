# Checks touched in the response to pre-review 2 (run with python3 -I)
from fractions import Fraction as F
from math import factorial, comb
from itertools import permutations
N=8
Zc=[1 if n==1 else 0 for n in range(N)]
Uc=[1 if n>=1 else 0 for n in range(N)]
print("Z.egf coeffs", [F(Zc[n],factorial(n)) for n in range(N)])
print("U.egf coeffs", [F(Uc[n],factorial(n)) for n in range(N)],
      "e^x-1:", [F(0)]+[F(1,factorial(n)) for n in range(1,N)])
# narayana at n = 0
def nar(n,k): return (1 if n==0 else 0) if k==0 else comb(n,k)*comb(n,k-1)//n if n else 0
print("narayana 0 k", [nar(0,k) for k in range(4)])
# (k-1)! cyclic orders: permutations of Fin k that are one cycle on all of Fin k
def one_cycle(p):
    k=len(p); 
    if k==0: return False
    x,seen=0,set()
    while x not in seen: seen.add(x); x=p[x]
    return len(seen)==k
print("cyclic orders k=1..6", [sum(one_cycle(p) for p in permutations(range(k))) for k in range(1,7)],
      [factorial(k-1) for k in range(1,7)])
# P(1) = Delta^d p(0) = d! lead p, p = 3n^2 - n + 5
p=lambda n:3*n*n-n+5; d=2
print("Delta^2 p(0)", sum((-1)**(d-k)*comb(d,k)*p(k) for k in range(d+1)), "= 2!*3 =", 2*3)
# necklaces (65), binary: N_n = (1/n) sum phi(k) 2^{n/k}
from math import gcd
phi=lambda m: sum(1 for i in range(1,m+1) if gcd(i,m)==1)
print("binary necklaces", [sum(phi(k)*2**(n//k) for k in range(1,n+1) if n%k==0)//n for n in range(1,10)])
