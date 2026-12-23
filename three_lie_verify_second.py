# Theorem F, second verifier of the three-lie chain strategy; reads only the table three_lie_strategy/n4095_q24.txt. No arguments.
import sys,random
I=[(i,m) for i in range(4) for m in range(4-i)]; P={c:a for a,c in enumerate(I)}
def load(f):
    T={}
    for l in open(f).read().split('\n')[1:]:
        if l.strip():
            a,b=l.split('|');T[tuple(map(int,a.split()))]=tuple(map(int,b.split()))
    return T
def children(c,k,S,ch):
    # layer S contains elements missed by exactly S YES sets; F = all m<S plus ch from layer S
    assert 0<=S<=min(k,3)
    Y=[0]*10;N=[0]*10
    for a,(i,m) in enumerate(I):
        assert c[a]>=0
        if m<S: f=c[a]; assert ch[a]==0
        elif m==S: f=ch[a]; assert 0<=f<=c[a]
        else: f=0; assert ch[a]==0
        Y[a]+=f; N[a]+=c[a]-f
        if (i,m+1) in P: Y[P[i,m+1]]+=c[a]-f
        if (i+1,m) in P: N[P[i+1,m]]+=f
    return (tuple(Y),min(k+1,4)),(tuple(N),k)
def verify(T,n,q):
    st=[((n,)+(0,)*9,0,q)];seen=set(st);inner=0;term=0
    while st:
        c,k,l=st.pop()
        assert not any(c[a] for a,(i,m) in enumerate(I) if m>k)
        alive=sum(c)+(k<=3)
        if alive<=1: term+=1; continue
        if l==0: return 'FAIL level0',c,k
        e=T.get(c+(k,l))
        if e is None: return 'FAIL no entry',c,k,l
        inner+=1
        for d,kk in children(c,k,e[0],e[1:]):
            s=(d,kk,l-1)
            if s not in seen: seen.add(s);st.append(s)
    return 'OK',inner,term
T=load('three_lie_strategy/n4095_q24.txt');print('entries',len(T))
print('n=4095 q=24 (result, states, states with at most one object alive):',verify(T,4095,24))
print('control n=4096:',verify(T,4096,24)); print('control q=23:',verify(T,4095,23))
random.seed(1);r=[0,0]
for key in random.sample(sorted(T),40):
    v=T[key];U=dict(T);S=v[0]
    for a,(i,m) in enumerate(I):
        if m==S and key[a]>1:
            w=list(v);w[a+1]=0 if v[a+1]>key[a]//2 else key[a];U[key]=tuple(w);break
    else: continue
    try: x=verify(U,4095,24)[0]
    except AssertionError: x='FAIL'
    r[x=='OK']+=1
print('control, one query changed: [rejected, still correct]',r)
