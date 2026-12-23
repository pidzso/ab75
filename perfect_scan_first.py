# Proposition 4.3(b): all V_e(q) = 2^r with 2^(q-r) >= 4, and the hypotheses of the second part of Theorem E for them.
# usage: python perfect_scan_first.py EMAX QMAX
import sys
from math import comb
def V(e,j):
    return sum(comb(j,i) for i in range(0,e+1)) if e>=0 else 0
EMAX=int(sys.argv[1]); QMAX=int(sys.argv[2])
out=[]
for e in range(1,EMAX+1):
    v=V(e,0)
    for q in range(0,QMAX+1):
        v=V(e,q)
        if v & (v-1)==0:
            r=v.bit_length()-1; b=q-r
            if b<0: continue
            m=2**b
            # hypotheses of the second part of Theorem E
            j=q-2
            if m<4 or j<0:
                pass; continue
            G=V(e,j)-2*V(e-1,j)
            H=2*V(e,j)>V(e,q)
            # no integer s1 with (4 s1 - m)(q-1-e) = m e, 0<=s1<=m/2
            d=q-1-e
            if d<=0: crit='d<=0'
            else:
                num=m*e
                if num % d: crit='no solution'
                else:
                    u=num//d
                    crit='no solution' if (u+m)%4 or not (0<= (u+m)//4 <= m//2) else 'solution s1=%d'%((u+m)//4)
            out.append((e,q,r,'m=2^%d'%b,'G>0' if G>0 else 'G<=0','2V(q-2)>V(q)' if H else 'FAIL H',crit))
for o in out:
    print(o)
print("listed: all (e,q,r,m,...) with V_e(q)=2^r, m=2^(q-r)>=4, 1<=e<=%d, q<=%d"%(EMAX,QMAX))
print("those with e>=2:",[(o[0],o[1]) for o in out if o[0]>=2])
