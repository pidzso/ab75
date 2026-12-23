package main
// Two-lie chain game of Section 2.2, exact, all queries, and the balanced sweep of Proposition 3.3(b).
// usage: chain_sweep thresholds | sweep | sweep_control | base WEIGHT
// State: a0,a1,a2 (layer 0, i=0,1,2), b0,b1 (layer 1), c0 (layer 2), k.
import ("fmt";"os";"strconv")
type S struct{a0,a1,a2,b0,b1,c0 int16;k,l int8}
var memo=map[S]bool{}
func V(r,j int)int{ if r<0{return 0}; s:=1; if r>=1{s+=j}; if r>=2{s+=j*(j-1)/2}; return s}
func wt(s S)int{l:=int(s.l); return int(s.a0)*V(2,l)+int(s.a1+s.b0)*V(1,l)+int(s.a2+s.b1+s.c0)+V(2-int(s.k),l)}
func inc(k int8)int8{if k<3{return k+1};return 3}
func win(s S)bool{
 if wt(s)>1<<uint(s.l){return false}
 n:=s.a0+s.a1+s.a2+s.b0+s.b1+s.c0; if s.k<3{n++}
 if n<=1{return true}
 if s.l==0{return false}
 if v,ok:=memo[s];ok{return v}
 r:=solve(s); memo[s]=r; return r}
// for fixed main choices, the free weight-1 class z in [0,Z]: YES gains z, NO loses z. try the balanced value first, then all.
func try(yp,np *S,yf,nf *int16,Z int16)bool{
 y,n:=*yp,*np
 h:=1<<uint(y.l); lo:=wt(n)-h; if lo<0{lo=0}; hi:=h-wt(y); if hi>int(Z){hi=int(Z)}
 if lo>hi{return false}
 // YES win is monotone decreasing in z, NO win monotone increasing in z: binary search largest z with YES won
 yb,nb:=*yf,*nf
 a,b:=lo-1,hi
 for a<b{m:=(a+b+1)/2; *yf=yb+int16(m); if win(*yp){a=m}else{b=m-1}}
 *yf=yb
 if a<lo{return false}
 *nf=nb-int16(a); r:=win(*np); *nf=nb; return r}
func order(n int16)[]int16{o:=[]int16{};c:=n/2;for d:=int16(0);d<=n;d++{if c+d<=n{o=append(o,c+d)};if d>0&&c-d>=0{o=append(o,c-d)}};return o}
func solve(s S)bool{
 l:=s.l-1
 for _,x:=range order(s.a0){for _,y:=range order(s.a1){
  Y:=S{x,y,0,s.a0-x,s.a1-y,s.b0,inc(s.k),l}; N:=S{s.a0-x,s.a1-y+x,s.a2+y,s.b0,s.b1,s.c0,s.k,l}
  if try(&Y,&N,&Y.a2,&N.a2,s.a2){return true}}}
 if s.k>=1{for _,x:=range order(s.b0){
  Y:=S{s.a0,s.a1,s.a2,x,0,s.b0-x,inc(s.k),l}; N:=S{0,s.a0,s.a1,s.b0-x,s.b1+x,s.c0,s.k,l}
  if try(&Y,&N,&Y.b1,&N.b1,s.b1){return true}}}
 if s.k>=2{ Y:=S{s.a0,s.a1,s.a2,s.b0,s.b1,0,inc(s.k),l}; N:=S{0,s.a0,s.a1,0,s.b0,s.c0,s.k,l}
  if try(&Y,&N,&Y.c0,&N.c0,s.c0){return true}}
 return false}
func base(T int){tot,lost:=0,0
 for k:=0;k<4;k++{ e:=V(2-k,8)
 for a0:=0;a0*37+e<=T;a0++{for a1:=0;a0*37+a1*9+e<=T;a1++{for b0:=0;a0*37+(a1+b0)*9+e<=T;b0++{ if k==0&&b0>0{break}
  r:=T-e-a0*37-(a1+b0)*9
  for b1:=0;b1<=r;b1++{ if k==0&&b1>0{break}
   for c0:=0;b1+c0<=r;c0++{ if k<2&&c0>0{break}
    tot++; if !win(S{int16(a0),int16(a1),int16(r-b1-c0),int16(b0),int16(b1),int16(c0),int8(k),8}){lost++}}}}}}}
 fmt.Println("base weight",T,"states",tot,"lost",lost,"memo",len(memo))}
// balanced sweep from level q+1 to level 8 with m-1 elements; the first query with the smallest |D| is taken, that is, the shorter initial part in a tie.
// order inside a layer: heavier first (ord=0, the rule of Proposition 3.3(b)) or lighter first (ord=1)
func sweep(q,ord,m int)int{ cur:=map[S]bool{S{int16(m-1),0,0,0,0,0,0,int8(q+1)}:true}
 for lv:=q+1;lv>8;lv--{ nx:=map[S]bool{}
  for s:=range cur{ best:=1<<62; var by,bn S
   j:=lv-1; d2:=j*(j-1)/2; d1:=j; d:=[3]int{d2,d1,1}
   layers:=[3][3]int16{{s.a0,s.a1,s.a2},{s.b0,s.b1,0},{s.c0,0,0}}
   tot:=0; for L:=0;L<3;L++{for i:=0;i+L<3;i++{tot+=int(layers[L][i])*d[i+L]}}
   ed:=0; if s.k<3 {ed=d[min3(int(s.k))]; if s.k>2{ed=0}}
   D:=-tot-ed
   ev:=func(L int,in [3]int16){ab:=D;if ab<0{ab=-ab}; if ab<best{best=ab; by,bn=child(s,L,in)}}
   ev(0,[3]int16{})
   for L:=0;L<3;L++{ if L>int(s.k){break}; var in [3]int16
    for t:=0;t<3-L;t++{ i:=t; if ord==1{i=2-L-t}
     for c:=int16(0);c<layers[L][i];c++{in[i]++;D+=2*d[i+L];ev(L,in)}}}
   if lv-1<8{panic(0)}
   nx[by]=true;nx[bn]=true}
  cur=nx}
 mx:=0;for s:=range cur{if w:=wt(s);w>mx{mx=w}};return mx}
func min3(k int)int{if k>2{return 2};return k}
func child(s S,L int,in [3]int16)(S,S){l:=s.l-1
 switch L{case 0: x,y,z:=in[0],in[1],in[2]; return S{x,y,z,s.a0-x,s.a1-y,s.b0,inc(s.k),l},S{s.a0-x,s.a1-y+x,s.a2-z+y,s.b0,s.b1,s.c0,s.k,l}
 case 1: x,z:=in[0],in[1]; return S{s.a0,s.a1,s.a2,x,z,s.b0-x,inc(s.k),l},S{0,s.a0,s.a1,s.b0-x,s.b1-z+x,s.c0,s.k,l}}
 z:=in[0]; return S{s.a0,s.a1,s.a2,s.b0,s.b1,z,inc(s.k),l},S{0,s.a0,s.a1,0,s.b0,s.c0-z,s.k,l}}
func main(){
 switch os.Args[1]{
 case "thresholds": for q:=5;q<=12;q++{ n:=1; for win(S{int16(n),0,0,0,0,0,0,int8(q)}){n++}; fmt.Println("q",q,"largest n+1 chain",n)}
 case "sweep": for q:=12;q<=17;q++{ m:=(1<<uint(q))/V(2,q); fmt.Println("sweep q",q,"elements",m-1,"max weight at level 8:",sweep(q,0,m),"(lighter first:",fmt.Sprint(sweep(q,1,m))+")")}
 case "sweep_control": for q:=12;q<=17;q++{ m:=(1<<uint(q))/V(2,q)*5/4; fmt.Println("control: sweep q",q,"elements",m-1,"max weight at level 8:",sweep(q,0,m),"at most 179:",sweep(q,0,m)<=179)}
 case "base": T,_:=strconv.Atoi(os.Args[2]); base(T)}}
