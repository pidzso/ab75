# One lie, second program: the predicate P, Lemmas 6.2 to 6.4, M(q), U(q), Corollaries 6.8 and 6.9, Proposition 6.11. Exact integers. No arguments.
import sys
from functools import lru_cache
from fractions import Fraction
sys.setrecursionlimit(10000)
@lru_cache(None)
def P(j,p,a):
    if j*a+p>2**j: return False
    if j<=3: return True
    h=2**(j-1)
    if p>=h: return P(j-1,a+p-h,a)
    return P(j-1,a,max(0,a-(h-p)//(j-1)))
beta=lambda j:(j-1)*(j-2)//2-1
# Lemma 6.2: all pairs for j<=7, unit steps for 8<=j<=12
bad=cnt=0
for j in range(0,8):
    N=2**j+2
    T=[(p,a) for p in range(N+1) for a in range(p+1) if P(j,p,a)]
    for p,a in T:
        for a2 in range(a+1):
            for p2 in range(a2,p+1):
                cnt+=1; bad+= not P(j,p2,a2)
print("Lemma 6.2, all pairs, j<=7:",cnt,"bad",bad)
bad=cnt=0
for j in range(8,13):
    for a in range(2**j//(j+1)+2):
        for p in range(a,2**j-j*a+1):
            if P(j,p,a):
                cnt+=1
                if p-1>=a: bad+= not P(j,p-1,a)
                if a: bad+= not P(j,p,a-1)
print("Lemma 6.2, unit steps, 8<=j<=12: states",cnt,"bad",bad)
bad=cnt=0; tight={}
for j in range(3,14):
    for a in range(2**j//(j+1)+2):
        for p in range(a,2**j-j*a+1):
            s=2**j-j*a-p
            if s>=beta(j): cnt+=1; bad+= not P(j,p,a)
            elif not P(j,p,a): tight[j]=max(tight.get(j,-1),s)
print("Lemma 6.3, 3<=j<=13: states",cnt,"bad",bad,"largest slack with P false",tight,"sigma",{j:beta(j) for j in range(3,14)})
def star(q,m):
    a=b=m
    for k in range(q-2):
        j=q-k
        if j*b+a>2**j: return False
        a,b=b,max(0,b-(2**(j-1)-a)//(j-1))
    return True
bad=0
for q in range(3,15):
    for m in range(1,2**q//(q+1)+4): bad+= star(q,m)!=P(q,m,m)
print("Lemma 6.4, sequence against P, q<=14: bad",bad)
def pelc_ok(q,m): return m*(q+1)+(q-1 if m%2 else 0)<=2**q
def pelc(q):
    m=2**q//(q+1)
    while not pelc_ok(q,m): m-=1
    return m
def M(q):
    m=2**q//(q+1)
    while not star(q,m): m-=1
    return m
Ms={q:M(q) for q in range(3,1201)}
print("M(3..20)",[Ms[q] for q in range(3,21)])
print("U(3..20)",[pelc(q) for q in range(3,21)])
gap={q:pelc(q)-Ms[q] for q in Ms}
print("U-M for q=3..60",[gap[q] for q in range(3,61)])
print("min of U-M for 7<=q<=1200:",min(gap[q] for q in range(7,1201)),"at q=1000:",gap[1000],"at q=1200:",gap[1200])
print("Corollary 6.9, U-M <= q(q-1)/(2(q+1)) for 3<=q<=1200:",all(2*(q+1)*gap[q]<=q*(q-1) for q in gap))
def q1(m):
    q=0
    while not pelc_ok(q,m): q+=1
    return q
def A(n):
    q=3
    while not star(q,n+1): q+=1
    return q
print("A(1..15)",[A(n) for n in range(1,16)])
print("Corollary 6.8, q1(n+1) <= A <= q1(n+1)+1 for n<=60000:",all(q1(n+1)<=A(n)<=q1(n+1)+1 for n in range(1,60001)))
for q in range(3,17):
    for m in range(2,pelc(q)+1): assert pelc_ok(q,m)
print("{m : q1(m)<=q} is an interval for q<=16")
for k in range(3,8):
    q=2**k-1; m=2**(2**k-k-1)
    print("Corollary 6.8, k",k,"q",q,"m=2^%d"%(2**k-k-1),"m(q+1)=2^q:",m*(q+1)==2**q,"| condition holds at q (control, must be False):",star(q,m),"at q+1:",star(q+1,m))
# numeric claims of the step
b=lambda j:beta(j-1)
print("Proposition 6.6, case B, (j+1)sigma+H/(j-1)<=H for 9<=j<3000:",all((j+1)*b(j)*(j-1)+2**(j-1)<=2**(j-1)*(j-1) for j in range(9,3000)),"; at j=8 it fails:",9*b(8)+Fraction(128,7),"> 128")
