"""One lie. (1) Builds the chain strategy of Section 6 for n=M(q)-1, 3<=q<=QTREE, as an explicit tree of sets, writes it to
trees_one_lie/n<n>_q<q>.txt (line "path: query" or "path= label", label 0 = "empty") and tests every leaf against all sets E and all
lie positions; the tree with exchanged root subtrees must fail. (2) M(q) from the predicate P, U(q) from Pelc's inequality, and
U(q)-M(q) for q<=QGAP (Table 3, Figure 4, Proposition 6.11). beta(j) is sigma_j of Lemma 6.3.
usage: python one_lie_trees_and_table.py QTREE QGAP"""
import os,sys,time
sys.setrecursionlimit(100000)
def P(j,p,a):
    while True:
        if j*a+p>1<<j: return False
        if j<=3: return True
        h=1<<(j-1)
        if p>=h: p=a+p-h
        else: p,a=a,max(0,a-(h-p)//(j-1))
        j-=1
beta=lambda j:(j-1)*(j-2)//2-1 if j>=3 else 0
def pelc(q):
    m=(1<<q)//(q+1)
    while m%2 and m*(q+1)+q-1>1<<q: m-=1
    return m
def M(q):
    hi=pelc(q)+1; lo=max(1,((1<<q)-beta(q))//(q+1))   # P true at lo (Lemma 6.3), false at hi
    assert P(q,lo,lo) and not P(q,hi,hi)
    while hi-lo>1:
        mid=(lo+hi)//2
        if P(q,mid,mid): lo=mid
        else: hi=mid
    return lo
def crit(j,k,a,b,o):
    if k==0 and o==0 or k==2 and a==0: return False
    if j==0: return a+b+o<=1
    if k!=2 and j>=6 and a==7 and b<=5 and o==(1<<j)-7*j-12: return False   # exceptional
    return a*(j+1)+b+o<=1<<j and P(j,a+o,a)
def move(j,k,a,b,o):
    p=a+o; h=1<<(j-1)
    if k!=2 and p>=h and j>=4: return ('out',p-h)
    if j>=9:   # the move of the proof
        xs=max(0,a-(h-p)//(j-1)); x=min(a,max(xs,beta(j-1)))
        if k==2: x=min(x,a-1)
        return ('in',x,max(0,(j-1)*(a-x)+p+b-h))
    for x in range(a+(k!=2)):
        for y in range(b+1):
            if crit(j-1,0 if k==2 else 1,x,y,a-x) and crit(j-1,k,a-x,b-y+x,o): return ('in',x,y)
    for g in range(o+(k==1)):
        if crit(j-1,1,a,b,g) and crit(j-1,k,0,a,o-g): return ('out',g)
def build(j,k,Y,a,b,o):  # a,b,o tuples of elements; the object "empty" is the element 0, kept last in its tuple
    assert crit(j,k,len(a),len(b),len(o)),(j,k,len(a),len(b),len(o))
    if j==0:
        t=a+b+o; return t[0] if t else 0
    m=move(j,k,len(a),len(b),len(o))
    if m[0]=='in':
        _,x,y=m; F=frozenset(a[:x]+b[:y]); assert 0 not in F
        return (F,build(j-1,0 if k==2 else 1,F,a[:x],b[:y],a[x:]),build(j-1,k,Y,a[x:],b[y:]+a[:x],o))
    g=m[1]; F=Y|frozenset(o[:g]); assert 0 not in F
    return (F,build(j-1,1,Y,a,b,o[:g]),build(j-1,k,F,(),a,o[g:]))
def verify(n,T):   # reads only the tree; largest E consistent with each lie position and avoiding the answer
    full=(1<<(n+1))-2; bits={}
    def bm(F):
        if F not in bits: bits[F]=sum(1<<i for i in F)
        return bits[F]
    bad=0; depth=0
    st=[(T,())]
    while st:
        t,h=st.pop()
        if isinstance(t,tuple):
            f=bm(t[0]); st+= [(t[1],h+((f,1),)),(t[2],h+((f,0),))]; continue
        depth=max(depth,len(h))
        for lie in range(-1,len(h)):
            E=full; ys=[]
            for i,(f,r) in enumerate(h):
                if r^(i==lie): ys.append(f)
                else: E&=~f
            if t:
                if not ys: bad+=1
                E&=~(1<<t)
            if E and all(E&f for f in ys): bad+=1
    return bad,depth
def ranges(F):   # {1,2,3,7} -> "1-3,7"
    out=[]; L=sorted(F); i=0
    while i<len(L):
        k=i
        while k+1<len(L) and L[k+1]==L[k]+1: k+=1
        out.append(str(L[i]) if i==k else f"{L[i]}-{L[k]}"); i=k+1
    return ",".join(out)
def write(T,name):
    with open(name,"w",newline="\n") as f:
        st=[("",T)]
        while st:
            p,t=st.pop()
            if isinstance(t,tuple):
                f.write(f"{p}: {ranges(t[0])}\n"); st+=[(p+"N",t[2]),(p+"Y",t[1])]
            else: f.write(f"{p}= {t}\n")
QT,QG=int(sys.argv[1]),int(sys.argv[2])
os.makedirs("trees_one_lie",exist_ok=True)
for q in range(3,QT+1):
    t0=time.time(); n=M(q)-1
    T=build(q,2,frozenset(range(1,n+1)),tuple(range(1,n+1))+(0,),(),())
    write(T,f"trees_one_lie/n{n}_q{q}.txt")
    v=verify(n,T); w=verify(n,(T[0],T[2],T[1]))
    print(f"q={q} n={n} tree: violations={v[0]} depth={v[1]}; control, root subtrees exchanged: violations={w[0]}; {time.time()-t0:.1f}s",flush=True)
t0=time.time()
g={q:pelc(q)-M(q) for q in range(3,QG+1)}
print("M(3..20)",[M(q) for q in range(3,21)])
print("U(3..20)",[pelc(q) for q in range(3,21)])
print("U-M for q=3..60",[g[q] for q in range(3,min(61,QG+1))])
print(f"7<=q<={QG} with U-M=0:",[q for q in g if q>=7 and g[q]==0])
print("U-M at",{q:g[q] for q in range(100,QG+1,100)},f"{time.time()-t0:.1f}s")
