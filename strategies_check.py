# Checks every strategy of the folder, reading only the strategies: the trees for two lies and one lie by the leaf test of Section 8,
# play for n=7, Figure 3, the Renyi-Ulam strategies, the three-lie chain table. No arguments.
import sys, itertools, random
from functools import lru_cache
from math import comb
def V(r,j): return sum(comb(j,i) for i in range(r+1)) if r>=0 else 0
def span(x): a,_,b=x.partition('-'); return range(int(a),int(b or a)+1)
def load(f):
    T={}
    for L in open(f):
        L=L.rstrip('\n')
        i=min(k for k in (L.find(':'),L.find('=')) if k>=0); key=L[:i]; v=L[i+1:].strip()
        if L[i]=='=': T[key]=('L',v)
        else: T[key]=('Q',frozenset(y for x in v.split(',') if x for y in span(x)))
    return T
def badleaves(T,n,q,e=2):
    bad=0;full=(1<<n)-1;seen=0
    st=[('',[])]
    while st:
        k,p=st.pop()
        if k not in T: return 'missing'
        t,v=T[k]
        if t=='Q':
            if len(k)>=q or any(x<1 or x>n for x in v): return 'illegal'
            F=sum(1<<(x-1) for x in v); st+= [(k+'Y',p+[(F,1)]),(k+'N',p+[(F,0)])]; continue
        seen+=1; ok=True
        lab=None if not v.isdigit() else int(v)
        for r in range(e+1):
            for D in itertools.combinations(range(len(p)),r):
                S=full; ys=[]
                for i,(F,a) in enumerate(p):
                    if (a^(i in D)): ys.append(F)
                    else: S&=~F
                if lab: S&=~(1<<(lab-1)); w=all(S&F for F in ys)
                else: w=S!=0 and all(S&F for F in ys)
                if w: ok=False;break
            if not ok:break
        bad+=not ok
    return bad,seen
print('trees: (bad leaves, leaves)')
random.seed(2)
for n,q in((7,9),(14,10),(25,11),(45,12)):
    T=load(f'trees_two_lies/n{n}_q{q}.txt'); r=badleaves(T,n,q)
    Q=[k for k in T if T[k][0]=='Q']; rej=0
    for _ in range(20):
        k=random.choice(Q); U=dict(T); U[k]=('Q',T[k][1]^{random.randint(1,n)}); b=badleaves(U,n,q); rej+= b=='missing' or b[0]>0
    sw={('' if not k else ('N' if k[0]=='Y' else 'Y')+k[1:]):v for k,v in T.items()}
    print(n,q,r,'control, one element changed (some changes are harmless): rejected',rej,'of 20; control, root subtrees exchanged:',badleaves(sw,n,q), 'depth',max(map(len,T)))
for n,q in((1,3),(1,4),(3,5),(7,6),(14,7),(26,8),(48,9),(89,10),(167,11),(311,12),(581,13),(1088,14)):
    T=load(f'trees_one_lie/n{n}_q{q}.txt'); sw={('' if not k else ('N' if k[0]=='Y' else 'Y')+k[1:]):v for k,v in T.items()}
    print('one lie',n,q,badleaves(T,n,q,1),'control, root subtrees exchanged:',badleaves(sw,n,q,1),flush=True)
T=load('trees_two_lies/n7_q9.txt'); runs=wrong=0
for E in range(128):
    def play(k,l):
        global runs,wrong
        t,v=T[k]
        if t=='L':
            runs+=1; wrong+= not((E>>(int(v)-1))&1 if v!='0' else E==0); return
        a='Y' if any(E>>(x-1)&1 for x in v) else 'N'
        play(k+a,l)
        if l<2: play(k+('N' if a=='Y' else 'Y'),l+1)
    play('',0)
print('play n=7 runs',runs,'wrong',wrong)
fig={'':'1234','Y':'12','N':'56','YY':'1','YN':'34','NY':'5','NN':'123456','YYY':'','YYN':'2','YNY':'3','YNN':'1234','NYY':'','NYN':'6','NNY':'1234','NNN':'123456'}
b={'':'34','Y':'3','N':'2','YY':'4','YN':'4','NY':'2','NN':'2','YYY':'4','YNN':'2','NYN':'2','NNY':'2'}
lb={'YYN':3,'YNY':4,'NYY':2,'NNN':1,'YYYY':4,'YYYN':3,'YNNY':2,'YNNN':1,'NYNY':2,'NYNN':1,'NNYY':2,'NNYN':1}
print('Figure 3 top',all(T[k]==('Q',frozenset(map(int,v))) for k,v in fig.items()),'bottom',all(T['YYYNN'+k]==('Q',frozenset(map(int,v))) for k,v in b.items()) and all(T['YYYNN'+k]==('L',str(v)) for k,v in lb.items()))
# generic ulam win (exact boolean, memo) with weight-1 class by interval
@lru_cache(None)
def cl2(l,a,b):
    if a*V(2,l)+b*(l+1)>2**l: return -1
    if l==0: return 1-a-b
    best=-1; cap=2**l-a*V(2,l)-b*(l+1)
    for x in sorted(range(a+1),key=lambda x:abs(2*x-a)):
        for y in sorted(range(b+1),key=lambda y:abs(2*y-b)):
            A=cl2(l-1,x,a-x+y)
            if A<b-y: continue
            B=cl2(l-1,a-x,b-y+x)
            if B<y: continue
            best=max(best,A+B-b)
            if best==cap: return best
    return best
import collections
@lru_cache(None)
def cl3(l,a,b,c):  # largest d for three lies
    if a*V(3,l)+b*V(2,l)+c*(l+1)>2**l: return -1
    if l==0: return 1-a-b-c
    best=-1; cap=2**l-a*V(3,l)-b*V(2,l)-c*(l+1)
    for x in sorted(range(a+1),key=lambda x:abs(2*x-a)):
        for y in sorted(range(b+1),key=lambda y:abs(2*y-b)):
            for z in sorted(range(c+1),key=lambda z:abs(2*z-c)):
                A=cl3(l-1,x,a-x+y,b-y+z)
                if A<c-z: continue
                B=cl3(l-1,a-x,b-y+x,c-z+y)
                if B<z: continue
                best=max(best,A+B-c)
                if best==cap: return best
    return best
def ver(f,mut=False):
    L=open(f).read().split('\n'); e,q,m,base=map(int,L[0].split()); T={}
    for x in L[1:]:
        if x.strip(): v=list(map(int,x.split())); T[tuple(v[:5])]=v[5:9]
    k0=(q,m,0,0,0)
    if mut: T[k0]=[T[k0][0]+1]+T[k0][1:]
    st=[k0];seen=set();err=0
    while st:
        s=st.pop()
        if s in seen: continue
        seen.add(s); l,a,b,c,d=s
        if l<=base:
            err+= not((c<=cl2(l,a,b) and d==0) if e==2 else d<=cl3(l,a,b,c)); continue
        if s not in T: err+=1; continue
        x,y,z,w=T[s]
        if not(0<=x<=a and 0<=y<=b and 0<=z<=c and 0<=w<=d): err+=1; continue
        if e==2: Y=(l-1,x,a-x+y,b-y+z,0);N=(l-1,a-x,b-y+x,c-z+y,0)
        else: Y=(l-1,x,a-x+y,b-y+z,c-z+w);N=(l-1,a-x,b-y+x,c-z+y,d-w+z)
        st+=[Y,N]
    return len(seen),err
print('Renyi-Ulam strategies: (states, errors)')
for f in('e2_q18_m1524','e2_q24_m55738','e2_q28_m659546','e2_q42_m4865095698','e2_q48_m239146114452','e3_q20_m776','e3_q24_m7216'):
    print(f,ver(f'ulam_strategies/{f}.txt'),'control, first question changed:',ver(f'ulam_strategies/{f}.txt',True),flush=True)
# three-lie chain table: classes (i,l) i+l<=3 in the order of the file (i outer), then k, level | type, chosen numbers
C=[(i,l) for i in range(4) for l in range(4-i)]; tab={}
f=open('three_lie_strategy/n4095_q24.txt'); print(f.readline().strip())
for L in f:
    p,r=L.split('|'); p=tuple(map(int,p.split())); r=tuple(map(int,r.split())); tab[p]=r
def chain(mut=False):
    st=[(4095,)+(0,)*9+(0,24)]; seen=set(); err=0
    while st:
        s=st.pop()
        if s in seen or sum(s[:10])+(s[10]<=3)<=1: continue
        seen.add(s); c=dict(zip(C,s)); k,j=s[10],s[11]
        if j==0 or s not in tab: err+=1; continue
        S,d=tab[s][0],dict(zip(C,tab[s][1:]))
        if mut and j==24: d[(0,0)]+=300
        if not 0<=S<=min(k,3) or any(not 0<=d[x]<=c[x] or (x[1]!=S and d[x]) for x in C): err+=1; continue
        Y=dict.fromkeys(C,0); N=dict.fromkeys(C,0)
        for (i,l) in C:
            a=c[(i,l)] if l<S else d[(i,l)] if l==S else 0; b=c[(i,l)]-a
            Y[(i,l)]+=a; N[(i,l)]+=b
            if i+l<3: Y[(i,l+1)]+=b; N[(i+1,l)]+=a
        st+=[tuple(Y[x] for x in C)+(min(k+1,4),j-1),tuple(N[x] for x in C)+(k,j-1)]
    return len(seen),err
print('three-lie chain table: (states, errors)',chain(),'control, first query changed:',chain(True),flush=True)
