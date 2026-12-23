# Verifies the strategy trees of a folder (files n<n>_q<q>.txt) for e lies, reading only the trees: the leaf criterion of Section 8,
# and for n<=15 play against all sets E and all placements of lies. usage: python tree_verify_second.py FOLDER e
import sys, itertools, random, os, re
def elems(r):   # "1-3,7" -> 1,2,3,7
    for x in r.split(","):
        if x.strip():
            a,_,b=x.partition("-"); yield from range(int(a),int(b or a)+1)
def load(fn):
    T={}
    for l in open(fn):
        l=l.rstrip('\n')
        if not l.strip(): continue
        i=min(x for x in (l.find(':'),l.find('=')) if x>=0)
        p,k,r=l[:i],l[i],l[i+1:].strip()
        assert p not in T and set(p)<=set('YN')
        if k==':': T[p]=('q',sum(1<<(x-1) for x in elems(r)))
        else: T[p]=('l',r)
    return T
def crit(T,n,q,e=2):
    full=(1<<n)-1; bad=0; leaves=0; seen=0; st=[('',[])]
    while st:
        p,h=st.pop(); seen+=1
        t=T[p]
        if t[0]=='q':
            assert len(p)<q and t[1]&~full==0
            st.append((p+'Y',h+[(1,t[1])])); st.append((p+'N',h+[(0,t[1])])); continue
        leaves+=1
        if int(t[1])>0: a=1<<(int(t[1])-1); emptyok=False
        else: a=0; emptyok=True
        if not emptyok and sum(y for y,F in h)<=e: bad+=1; continue      # empty set alive but an element is named
        ok=True
        for D in itertools.combinations(range(len(h)),min(e,len(h))):
            X=full&~a
            for i,(y,F) in enumerate(h):
                if not y and i not in D: X&=~F
            if X and all(X&F for i,(y,F) in enumerate(h) if y and i not in D): ok=False;break
        bad+=not ok
    assert seen==len(T),(seen,len(T))
    return leaves,bad
def brute(T,n,q,e=2,restrict=None):
    m=restrict or n; bad=0; runs=0
    for E in range(1<<m):
        st=[('',0)]
        while st:
            p,l=st.pop(); t=T[p]
            if t[0]=='l':
                runs+=1; s=t[1]
                bad+= (not (E>>(int(s)-1)&1)) if int(s)>0 else E!=0
                continue
            tr='Y' if t[1]&E else 'N'
            st.append((p+tr,l))
            if l<e: st.append((p+('N' if tr=='Y' else 'Y'),l+1))
    return runs,bad
def main(fn,n,q,e):
    T=load(fn); print(fn,'nodes',len(T),'max depth',max(map(len,T)),'labels',len({t[1] for t in T.values() if t[0]=='l'}),'(leaves,bad)',crit(T,n,q,e))
    if n<=15: print('  played against all sets E and all lie placements (runs,wrong):',brute(T,n,q,e))
    random.seed(1); hit=0
    for _ in range(20):
        M=dict(T); k=random.choice([p for p in T if T[p][0]=='q']); f=M[k][1]^(1<<random.randrange(n)); M[k]=('q',f)
        hit+=crit(M,n,q,e)[1]>0
    print('  control, one element changed in one query (some changes are harmless): rejected',hit,'of 20')
    print('  control, root subtrees exchanged (leaves,bad)',crit({('' if not k else 'YN'[k[0]=='Y']+k[1:]):v for k,v in T.items()},n,q,e),flush=True)
D,e=sys.argv[1],int(sys.argv[2])
for (n,q),f in sorted((tuple(map(int,re.fullmatch(r'n(\d+)_q(\d+)\.txt',f).groups())),f) for f in os.listdir(D)): main(D+'/'+f,n,q,e)
