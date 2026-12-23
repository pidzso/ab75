# Theorem E and Proposition 4.3, second program: powers of two among V_e(q), and all pairs of first queries that meet the weight
# conditions of Lemma 4.1. No arguments.
from math import comb
def V(e,q): return sum(comb(q,i) for i in range(e+1)) if e>=0 else 0
def G(e,j): return comb(j,e)-V(e-1,j)
def pats(e,q,m):
    j=q-2;out=[];two=2**j
    a,b,c=V(e,j),V(e-1,j),V(e-2,j)
    for x in range(m):
        WY=x*V(e,q-1)+(m-x)*V(e-1,q-1);WN=(m-x)*V(e,q-1)+x*V(e-1,q-1)
        if max(WY,WN)>2**(q-1):continue
        for s1 in range(x+1):
            for t in range(m-x):
                k=min(x-s1,t)
                YY=s1*a+(x-s1+t)*b+(m-x-t)*c+k*max(0,a-2*b)
                YN=(x-s1)*a+(s1+m-x-t)*b+t*c
                if YY<=two and YN<=two: out.append((x,s1,t))
    return out
print('V3(23)',V(3,23),'G',G(3,21),'2V3(21)',2*V(3,21))
print('patterns (x,s1,t) of the first two queries for (e,q,m) = (3,23,4096)',pats(3,23,4096),'(3,23,4095)',pats(3,23,4095)[:5])
print('patterns (1,7,16)',pats(1,7,16),'(1,7,15)',pats(1,7,15),'(1,15,2048)',pats(1,15,2048),'(2,10,16)',pats(2,10,16))
def thmP(e,q):
    v=V(e,q)
    if v&(v-1): return None
    m=2**q//v
    if m<4 or 2**q%v: return None
    h=G(e,q-2)>0 and 2*V(e,q-2)>v
    d=(m*e)%(q-1-e)==0 and ((m*e)//(q-1-e)+m)%4==0 and (m*e)//(q-1-e)<=m
    return m.bit_length()-1,h and not d
print('e=1',[(q,thmP(1,q)) for q in range(1,3001) if thmP(1,q)])
print('e=2,q=90: G',G(2,88),'2V(88)',2*V(2,88),'V(90)',V(2,90),'2*2^78 mod 87',(2*2**78)%87)
res=[]
# incremental V
for q in range(1,3001):
    c=1;v=1
    for e in range(1,41):
        c=c*(q-e+1)//e if e<=q else 0
        v+=c
        if e>=2 and v&(v-1)==0 and 2**q//v>=4: res.append((e,q,thmP(e,q)))
print('V_e(q)=2^r with 2^(q-r)>=4, 2<=e<=40, q<=3000: (e,q,(exponent of m, Theorem E applies))',res)
print('V_2(q) a power of two, q<=10^6',[q for q in range(10**6+1) if (lambda v:v&(v-1)==0)((q*q+q+2)//2)])
print('2^c-7 a square, 3<=c<=2000: c =',[(n,) for n in range(3,2001) if (lambda y:__import__("math").isqrt(y)**2==y)(2**n-7)])
