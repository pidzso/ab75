# Theorem F: checker of the chain-strategy table written by three_lie_search.
# usage: python three_lie_verify_first.py FILE [control]   (control: the first query gets 300 more elements)
# Reads only the table. Walks every path from the root (memoised on states) and checks:
# legality of each chain query (layer S <= min(K,e), choices only in layer S, within counts),
# children computed from the rules of the chain game, and that every leaf-level state (J = 0)
# and every state without a table entry has at most one alive object.
import sys
sys.setrecursionlimit(10000)
f=open(sys.argv[1])
e,M,Q=map(int,f.readline().split())
cls=[(i,m) for i in range(e+1) for m in range(e+1-i)]
NCl=len(cls)
tab={}
for line in f:
    a,b=line.split('|')
    a=list(map(int,a.split())); b=list(map(int,b.split()))
    st=tuple(a[:NCl])+(a[NCl],a[NCl+1])
    tab[st]=(b[0],tuple(b[1:1+NCl]))
def alive(st):
    return sum(st[:NCl])+(1 if st[NCl]<=e else 0)
pos={c:i for i,c in enumerate(cls)}
def kids(st,S,D):
    C=st[:NCl]; K=st[NCl]; J=st[NCl+1]
    Y=[0]*NCl; N=[0]*NCl
    for c,(i,m) in enumerate(cls):
        cnt=C[c]
        if m<S: inn=cnt
        elif m==S: inn=D[c]
        else: inn=0
        assert 0<=inn<=cnt
        if m!=S: assert D[c]==0
        out=cnt-inn
        Y[c]+=inn
        if out and i+m+1<=e: Y[pos[(i,m+1)]]+=out
        if inn and i+1+m<=e: N[pos[(i+1,m)]]+=inn
        N[c]+=out
    return tuple(Y)+(min(K+1,e+1),J-1), tuple(N)+(K,J-1)
done=set(); nodes=0
def check(st):
    global nodes
    if st in done: return
    if alive(st)<=1: done.add(st); return
    J=st[NCl+1]
    assert J>0, ("leaf with >=2 alive",st)
    assert st in tab, ("no entry",st)
    S,D=tab[st]
    assert 0<=S<=min(st[NCl],e), ("illegal layer",st,S)
    y,n=kids(st,S,D)
    nodes+=1
    check(y); check(n)
    done.add(st)
root=tuple((M-1) if c==(0,0) else 0 for c in cls)+(0,Q)
if sys.argv[2:]==["control"]:
    S0,D0=tab[root]; r0=pos[(0,0)]; tab[root]=(S0,D0[:r0]+(D0[r0]+300,)+D0[r0+1:])
try: check(root)
except AssertionError as x: print("REJECTED:",x.args[0]); sys.exit(1)
print("OK: e=%d M=%d Q=%d chain strategy verified, %d internal states"%(e,M,Q,nodes))
