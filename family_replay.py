# Theorem C(a): the count for 8<=q<=2000, and the strategy of Section 7 followed through all states for each of the 490 values of q,
# ending in the exact level-10 table tables/ulam_level10.txt (written by ulam_second). Also Theorem 5.1 at small q, Theorem B (interval
# lengths) and Theorem E for three lies. No arguments. Exact integers; ratios printed after "fraction" and "dens" are rounded.
import sys, time
from fractions import Fraction as Fr
from math import comb
V=lambda q:1+q+q*(q-1)//2
def Delta(h,q):
    if h%2==0 or q%4==1: return 0
    return q-2 if q%4==3 else (q-2)//2
# 1 brute delta
bad=0
for q in range(6,61):
    for h in range(q//2+1,q//2+41):
        m=min(abs((2*x-h)*comb(q-2,2)+(2*y-h)*(q-2)) for x in range(h//2-2,h//2+4) for y in range(h+1))
        bad+= m!=Delta(h,q)
print("delta mismatches",bad)
# 2 Theorem 5.1 against the exact thresholds for q<=14 (Table 2)
thr=dict(zip(range(5,15),[2,2,2,4,8,16,28,50,88,154])); cv=0; dv=[]
for q in range(5,15):
    for m in range(2,2**q//V(q)+1):
        s=2**q-m*V(q); won=m<=thr[q]
        if s<comb(q-1,2) and (m%2 or s<2*Delta(m//2,q)) and won: cv+=1; print("converse violated",q,m)
        if m%2==0 and 2**(q-1)<=m*V(q) and s>=2*Delta(m//2,q) and not won: dv.append((q,m))
print("Theorem 5.1(b) violations q=5..14:",cv,"; statement of Theorem 5.1(a) fails at small (q,m):",dv)
# 3 count
def cond(q):
    m,s=divmod(2**q,V(q))
    if m%2 or m<2: return None
    G=comb(q-2,2)-(q-1)
    if not s<G: return None
    h=m//2; M=2*comb(q-2,2); r=h*comb(q-1,2)%M
    # brute nearest integers, also range check
    s0=(h*comb(q-1,2))//M
    md=min(abs(M*t-h*comb(q-1,2)) for t in range(max(0,s0-1),min(h,s0+2)+1))
    assert (md>s)==(s<r<M-s)
    assert h*V(q-2)>2**(q-2) and m*V(q-1)>2**(q-1)
    return (m,s) if md>s else None
F=[(q,)+c for q in range(8,2001) if (c:=cond(q))]
E=[t for t in F if t[2]>=2*Delta(t[1]//2,t[0])]
print("hypotheses except s>=2Delta:",len(F),"<=100",sum(t[0]<=100 for t in F),"<400",sum(t[0]<400 for t in F),"<=1000",sum(t[0]<=1000 for t in F),"with s>=2Delta",len(E))
print("first",[t[0] for t in E][:16],"excluded",[t[0] for t in F if t not in E], "small m",[t[1] for t in E][:3])
# 4 replay of the strategy of Section 7 with the exact table at level 10
tab={}
for l in open('tables/ulam_level10.txt'):
    a,b,d=map(int,l.split()); tab[a,b]=d
def replay(q,m):
    cur={(m,0,0)}; nstate=0
    for l in range(q,10,-1):
        nx=set()
        for a,b,c in cur:
            nstate+=1
            C=(l-1)*(l-2)//2
            x=a//2
            if l==q-1 and c==0:
                if a%2==0: y=b//2
                else:
                    # minimise |D| over y
                    y0=(b*(l-1)+C*(a-2*x))//(2*(l-1)); y=min((abs((2*x-a)*C+(2*yy-b)*(l-1)),yy) for yy in range(y0-1,y0+3) if 0<=yy<=b)[1]
            else: y=b//2
            T=(2*x-a)*C+(2*y-b)*(l-1)
            z=min(max((c-T)//2,0),c)
            Y=(x,a-x+y,b-y+z); N=(a-x,x+b-y,y+c-z)
            for s in (Y,N):
                assert min(s)>=0
                if s[0]*V(l-1)+s[1]*l+s[2]>1<<(l-1): return ("overweight at level",l-1)
                nx.add(s)
        cur=nx
    for a,b,c in cur:
        if tab.get((a,b),-1)<c: return ("base lost",a,b,c)
    return nstate
t0=time.time(); ok=0; f=[]; mx=0
for q,m,s in E:
    r=replay(q,m)
    if isinstance(r,int): ok+=1; mx=max(mx,r)
    else: f.append((q,r))
print("replayed wins",ok,"of",len(E),"fails",f,"max states",mx,"time",round(time.time()-t0))
print("control, q with s<2Delta must fail:",[(q,replay(q,m)) for q,m,s in F if s<2*Delta(m//2,q)])
# general even m, q=50..64, sampled across the block + top even m
import random; random.seed(5); g=b=0
for q in range(50,65):
    lo,hi=2**(q-1)//V(q)+1,2**q//V(q)
    for m in [hi-hi%2-2*i for i in range(6)]+[2*random.randint(lo//2+1,hi//2) for _ in range(20)]:
        s=2**q-m*V(q)
        if s>=2*Delta(m//2,q):
            g+=1; r=replay(q,m); 
            if not isinstance(r,int): b+=1; print("FAIL",q,m,r)
print("other even m, q=50..64:",g,"replayed, failures",b)
# 5 bounds in the proof, exact
bb=0
for q in range(50,2001):
    for l in range(11,q-1):
        k=q-l
        if q>120 and 12<l<q-60 and l%17: continue
        if not (comb(k,2)<<(q-1))*1 >= V(q)*(((2*V(l)+l+5)<<k)+(q+1)*(k-1)): bb+=1
print("richness inequality failures",bb)
# 6 Theorem B
thc={9:7,10:13,11:25,12:45}
for q in (9,10,11,12): print("Theorem B, q",q,"bound",71*2**q//(128*V(q)),"chain thr",thc[q])
fi=None
for q in range(9,200):
    n=71*2**q//(128*V(q))-2**(q-1)//V(q-1); tot=2**q//V(q)-2**(q-1)//V(q-1)
    if n>0 and fi is None: fi=q
    if q in(17,18,19,20,25,30,40,100,199): print("  q",q,"count",n,"fraction",round(n/tot,4))
print("first nonempty",fi,"7/64=",7/64)
S=N=0;mind=9
for q in range(9,400):
    a,b_,c=2**(q-1)//V(q-1),71*2**q//(128*V(q)),2**q//V(q)
    S+=max(0,b_-a)
    if q>390: print("  dens at block end",round(float(Fr(S,c)),4),"at interval end",round(float(Fr(S,b_)),4)) if q==399 else None
# 7 three lies
V3=lambda e,j:sum(comb(j,i) for i in range(e+1))
def sl(e,q):
    m=2**q//V3(e,q); 
    out=[]
    for m in range(m,max(m-3,1),-1):
        if m%2: continue
        s=2**q-m*V3(e,q); G=V3(e,q-2)-2*V3(e-1,q-2); h=m//2
        C,C1=comb(q-2,e),comb(q-2,e-1)
        if s>=min(G,comb(q-1,e)) or h*V3(e,q-2)<=2**(q-2) or m*V3(e,q-1)<=2**(q-1): continue
        s0=(h*C+h*C1)//(2*C); md=min(abs((2*t-h)*C-h*C1) for t in range(max(0,s0-1),min(h,s0+2)+1))
        if md>s: out.append((q,m,s,md))
    return out
L=[x for q in range(8,400) for x in sl(3,q)]; print("e=3 <400:",len(L),L[:5])
print("e=2:",[x for q in (18,24,28) for x in sl(2,q)])
