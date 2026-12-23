# Lemma 4.1 and Theorem E by enumeration, for given e, q, m = n+1: for every size x of the first query and every second query on the
# YES branch (s1 elements inside the first query, t outside) the weight conditions at the children and grandchildren are tested, with
# k = min(x-s1,t) joined pairs after YES, YES. An empty list proves A_e(m-1) > q. usage: python two_query_patterns.py e q m
import sys
from math import comb
def V(l,j): return sum(comb(j,i) for i in range(l+1)) if l>=0 else 0
e,q,m=map(int,sys.argv[1:4])
n=m-1
cap=lambda lev: 2**lev
w=lambda mism,lev: V(e-mism,lev)
passing=[]
assert m*V(e,q)<=2**q, "root weight exceeds"
for x in range(0,n+1):
    WY=x*w(0,q-1)+(m-x)*w(1,q-1)
    WN=(m-x)*w(0,q-1)+x*w(1,q-1)
    if WY>cap(q-1) or WN>cap(q-1): continue
    for s1 in range(0,x+1):
        base_YY=s1*w(0,q-2)+(x-s1)*w(1,q-2)
        base_YN=(x-s1)*w(0,q-2)+s1*w(1,q-2)
        for t in range(0,n-x+1):
            YY=base_YY+t*w(1,q-2)+(m-x-t)*w(2,q-2)
            YN=base_YN+t*w(2,q-2)+(m-x-t)*w(1,q-2)
            if YY>cap(q-2) or YN>cap(q-2): continue
            k=min(x-s1,t)
            G=w(0,q-2)-2*w(1,q-2)
            if YY+k*G>cap(q-2): continue
            passing.append((x,s1,t))
print("e=%d q=%d m=%d: root sizes x feasible:"%(e,q,m), sorted(set(p[0] for p in passing)) or "none (beyond 2 levels)")
print("passing (x,s1,t) count:",len(passing), passing[:10])
