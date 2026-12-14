# weighted cycle lemma: n * sum_{codes} prod w(v_i) = k * sum_{all words} prod w(v_i)
# words v of length n over N with sum(v)+k = n; IsForestCode k v per the copied definition.
import itertools, random
from collections import Counter
def path(w,j): return sum(a-1 for a in w[:j])
def is_code(r,w): return all(-r < path(w,j) for j in range(len(w))) and path(w,len(w))==-r
def words(n,k):
    # all lists of length n of naturals with sum + k = n
    if n-k<0: return
    for v in itertools.product(range(n-k+1),repeat=n):
        if sum(v)+k==n: yield v
def mono(v): return tuple(sorted(Counter(v).items()))  # symbolic monomial in w_d
ok=True
for n in range(0,8):
    for k in range(0,n+3):
        L=Counter(); Rr=Counter()
        for v in words(n,k):
            m=mono(v); Rr[m]+=k
            if is_code(k,v): L[m]+=n
        L={a:b for a,b in L.items() if b}; Rr={a:b for a,b in Rr.items() if b}
        if L!=Rr: ok=False; print('FAIL',n,k,L,Rr)
        if (n,k) in [(0,0),(0,1),(1,0),(3,0),(3,1),(3,3),(2,3),(3,5)]:
            print((n,k),'words',sum(1 for _ in words(n,k)),'codes',sum(1 for v in words(n,k) if is_code(k,v)))
print('all ok' if ok else 'failures', 'n<=7, k<=n+2, symbolic weights')
# negative control: truncated subtraction, sum = n - k (natural), k > n
n,k=2,3
v=(0,)*n; print('trunc: zero word sum==n-k:', sum(v)==max(n-k,0), 'is_code', is_code(k,v), '-> 0 = k*w0^n')
