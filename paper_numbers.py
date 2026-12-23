# Recomputes numbers printed in the paper: Tables 1 and 3, the first row of Table 2 for q <= 10, Figure 4 (read from ab75.tex),
# Propositions 4.3, 4.4, 6.11 and 7.3, Theorems B and C. Exact integers and fractions. No arguments.
from math import comb
from fractions import Fraction as F
from functools import lru_cache
import sys, re, functools
print=functools.partial(print,flush=True)
sys.setrecursionlimit(100000)
def Ve(e,q): return sum(comb(q,i) for i in range(e+1)) if e>=0 else 0
V=lambda q:1+q+q*(q-1)//2
G=lambda j:comb(j,2)-j-1
def Dl(h,q): return 0 if h%2==0 or q%4==1 else (q-2 if q%4==3 else F(q-2,2))
def minR(e,q,m):
    h=m//2; A=comb(q-2,e); B=h*comb(q-2,e-1)
    c=(h*A+B)//(2*A); return min(abs((2*s-h)*A-B) for s in range(max(0,c-2),min(h,c+3)+1) if 0<=s<=h)
def Ge(e,j): return comb(j,e)-Ve(e-1,j)
def hyp(q):
    m,s=divmod(2**q,V(q))
    if m%2 or s>=G(q-2): return None
    r=minR(2,q,m)
    if r<=s: return None
    return (q,m,s,G(q-2),r,2*Dl(m//2,q), s>=2*Dl(m//2,q))
L=[x for x in map(hyp,range(8,2001)) if x]
fam=[x for x in L if x[-1]]
print("Theorem C(a): hypotheses except s>=2Delta",len(L),"all hypotheses",len(fam),[x[0] for x in fam if x[0]<=90])
print("excluded by s<2Delta",[x[0] for x in L if not x[-1]])
print("Table 1: q m s G min 2Delta")
for x in fam[:8]: print(*x[:6])
print("q=68: (q,m,s,G,min,2Delta,s>=2Delta)",[x for x in L if x[0]==68])
# brute min for q=18 control
h=762; print("minimum in (4) for q=18 over all s1:",min(abs((2*s-h)*comb(16,2)-h*16) for s in range(h+1)))
for e,q,m in((3,20,776),(3,24,7216),(3,23,4096),(2,90,2**78)):
    s=2**q-m*Ve(e,q); print("Theorem E, e q m:",e,q,m,"s",s,"G",Ge(e,q-2),"C",comb(q-1,e),"ii",m//2*Ve(e,q-2)>2**(q-2),"min",minR(e,q,m), "L",m*Ve(e,q-1)>2**(q-1))
# thm B
em=[q for q in range(9,40) if (71*2**q)//(128*V(q))<=2**(q-1)//V(q-1)]
print("Theorem B: empty intervals for q =",em); 
for q in(20,25): a=2**(q-1)//V(q-1); b=(71*2**q)//(128*V(q)); print("Theorem B: q",q,"interval",a+1,b,"length",b-a)
print("floor(2^q/V(q)), q=5..11:",[2**q//V(q) for q in range(5,12)],"proof of Theorem A, 191/172*128+37 < 179.15:",F(191,172)*128+37<F(17915,100),"V(18),V(19):",V(18),V(19))
# one lie
def P(j,p,a):
    while True:
        if j*a+p>2**j: return False
        if j<=3: return True
        H=2**(j-1)
        if p>=H: p,a=a+p-H,a
        else: p,a=a,max(0,a-(H-p)//(j-1))
        j-=1
def star(q,m):
    x0=x1=m
    for k in range(q-2):
        if (q-k)*x1+x0>2**(q-k): return False
        x0,x1=x1,max(0,x1-(2**(q-k-1)-x0)//(q-k-1))
    return True
def big(f,hi):
    lo=1; hi+=1
    while hi-lo>1:
        c=(lo+hi)//2
        if f(c): lo=c
        else: hi=c
    return lo
def U(q):
    best=2**q//(q+1)
    while not(best*(q+1)+(q-1 if best%2 else 0)<=2**q): best-=1
    return best
def M(q):
    lo=max(1,2**q//(q+1)-q); hi=U(q)+1
    if not star(q,lo): lo=1
    while hi-lo>1:
        c=(lo+hi)//2
        if star(q,c): lo=c
        else: hi=c
    assert star(q,lo) and not star(q,lo+1)
    return lo
print("M",[M(q) for q in range(3,21)]);print("U",[U(q) for q in range(3,21)])
assert all(P(q,m,m)==star(q,m) for q in range(3,15) for m in range(1,2**q//(q+1)+4))
t=open('ab75.tex',encoding='utf8').read()
g=[int(x) for x in re.search(r'count=\\i from 3\] in \{([\d,]+)\}',t).group(1).split(',')]
gap=[U(q)-M(q) for q in range(3,1201)]
print("Figure 4 equal",g==gap[:58],len(g)); print("gap min q>=7",min(gap[4:]),"gap1000",gap[997], "count bound", all(F(q*(q-1),2*(q+1))>=gap[q-3] for q in range(3,1201)))
# 5.1(a) proof ineqs, v
for q in range(50,3000):
    if q<400:
        for l in range(11,q-1):
            k=q-l; assert F(comb(k,2)*2**(l-1),V(q))>=2*V(l)+l+5+F((k-1)*(q+1),2**k)
    assert F(1024*(q-10),V(q))<33
print("Section 7.3: (18) holds for 50<=q<400; Section 7.4: bound on b holds for 50<=q<3000")
print("control, (18) must fail for q=14 at levels",[l for l in range(11,13) if not F(comb(14-l,2)*2**(l-1),V(14))>=2*V(l)+l+5+F((13-l)*15,2**(14-l))])
# Prop 4.3
print("Proposition 4.3(a), q<20000:",[q for q in range(0,20000) if V(q)&(V(q)-1)==0])
r=[]
for e in range(2,41):
    c=[1]+[0]*e
    for q in range(0,3001):
        v=sum(c)
        if v&(v-1)==0 and q-v.bit_length()+1>=2: r.append((e,q))
        for i in range(e,0,-1): c[i]+=c[i-1]
print("Proposition 4.3(b):",r)
# c_l table (section 8 formula) vs plain boolean recursion
@lru_cache(None)
def cl(l,a,b):
    if a*V(l)+b*(l+1)>2**l: return -1
    if l==0: return 1-a-b
    best=-1; cap=2**l-a*V(l)-b*(l+1)
    for x in sorted(range(a+1),key=lambda x:abs(2*x-a)):
        for y in sorted(range(b+1),key=lambda y:abs(2*y-b)):
            A=cl(l-1,x,a-x+y)
            if A<b-y: continue
            B=cl(l-1,a-x,b-y+x)
            if B<y: continue
            best=max(best,A+B-b)
            if best==cap: return best
    return best
@lru_cache(None)
def won(l,a,b,c):
    if a+b+c<=1: return True
    if l==0 or a*V(l)+b*(l+1)+c>2**l: return False
    return any(won(l-1,x,a-x+y,b-y+z) and won(l-1,a-x,b-y+x,c-z+y) for x in range(a+1) for y in range(b+1) for z in range(c+1))
bad=0;n=0
for l in range(0,7):
    for a in range(0,4):
        for b in range(0,7):
            for c in range(0,14):
                n+=1; bad+= won(l,a,b,c)!=(c<=cl(l,a,b))
print("Section 8, recursion for c_l against all questions: states",n,"different",bad)
print("Table 2, first row, q=5..10:",[max(m for m in range(1,2**q//V(q)+2) if cl(q,m,0)>=0) for q in range(5,11)])
print("Theorem C(b), three lost states (-1 = lost):",cl(9,9,0),cl(8,5,0),cl(8,4,12)>=0 and 'won' or cl(8,4,12), "won states",cl(9,8,0),cl(8,4,8),cl(10,16,0))
sh=[(a,b) for a in range(3) for b in range(61) if cl(10,a,b)!=1024-a*56-b*11]; print("Proposition 7.3: pairs (a,b) not won up to weight 1024:",len(sh),"of",sum(1024-a*56-b*11>=0 for a in range(3) for b in range(61)))
