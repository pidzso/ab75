// Renyi-Ulam game for e<=3 lies, second program. usage: ulam_second thr | base TABLEFILE | ver FILE... | enum e q m | st l a b c
// D(l,a,b,c) = max d such that (a,b,c,d) [3,2,1,0 lies left] is won with l questions, -1 if none.
// e=2 is the slice a=0.
package main
import ("bufio";"fmt";"os";"strconv";"strings")
type K struct{ l,a,b,c int32 }
var memo=map[K]int32{}
func V(e,j int)int{ s,c:=0,1; for i:=0;i<=e;i++{ s+=c; c=c*(j-i)/(i+1) }; return s}
func D(l,a,b,c int)int{
 cap:=(1<<l)-a*V(3,l)-b*V(2,l)-c*(l+1)
 if cap<0 {return -1}
 if l==0 { if a+b+c==0 {return 1}; if a+b+c==1 {return 0}; return -1 }
 k:=K{int32(l),int32(a),int32(b),int32(c)}
 if v,ok:=memo[k];ok {return int(v)}
 best:=-1
 for x:=(a+1)/2;x>=0&&best<cap;x-- { for dy:=0;dy<=b&&best<cap;dy++ {
  y:=b/2; if dy%2==1 {y+=(dy+1)/2} else {y-=dy/2}
  if y<0||y>b {continue}
  // YES (x,a-x+y,b-y+z,c-z+t)  NO (a-x,x+b-y,y+c-z,z+d-t)
  for dz:=0;dz<=c&&best<cap;dz++ {
   z:=c/2; if dz%2==1 {z+=(dz+1)/2} else {z-=dz/2}
   if z<0||z>c {continue}
   d1:=D(l-1,x,a-x+y,b-y+z); if d1<c-z {continue}
   d2:=D(l-1,a-x,x+b-y,y+c-z); if d2<z {continue}
   if d1+d2-c>best {best=d1+d2-c}
  }}}
 memo[k]=int32(best); return best }
func wt(e,l int,s []int64)int64{ w:=int64(0); for i,n:=range s { w+=n*int64(V(e-i,l)) }; return w}
// file: header "e q m base"; lines "level state(e+1) query(e+1)"
func verify(fn string, mut int)(string){
 f,_:=os.Open(fn); defer f.Close(); sc:=bufio.NewScanner(f); var e,q,m,base int
 tab:=map[string][]int64{}; first:=true; n:=0; err:=0
 for sc.Scan(){ t:=strings.Fields(sc.Text()); if len(t)==0||t[0][0]=='#' {continue}
  v:=make([]int64,len(t)); for i:=range t { v[i],_=strconv.ParseInt(t[i],10,64)}
  if first { e,q,m,base=int(v[0]),int(v[1]),int(v[2]),int(v[3]); first=false; continue}
  if n==mut { v[5+n%(e+1)]+=1 }; n++
  tab[fmt.Sprint(v[:e+2])]=v[5:5+e+1]; for i:=e+1;i<4;i++ { if v[1+i]!=0||v[5+i]!=0 {err++}} }
 start:=make([]int64,e+1); start[0]=int64(m)
 cur:=map[string][]int64{fmt.Sprint(start):start}; visited:=0; leaves:=0
 for l:=q;l>base;l-- { nx:=map[string][]int64{}
  for _,s:=range cur { visited++
   key:=fmt.Sprint(append([]int64{int64(l)},s...)); u,ok:=tab[key]; if !ok {err++;continue}
   bad:=false; for i:=range u { if u[i]<0||u[i]>s[i] {bad=true}}; if bad {err++;continue}
   y:=make([]int64,e+1); no:=make([]int64,e+1)
   for i:=0;i<=e;i++ { y[i]+=u[i]; no[i]+=s[i]-u[i]; if i<e { y[i+1]+=s[i]-u[i]; no[i+1]+=u[i] } }
   nx[fmt.Sprint(y)]=y; nx[fmt.Sprint(no)]=no }
  cur=nx }
 for _,s:=range cur { leaves++; r:=make([]int,4); for i,n:=range s { r[i+3-e]=int(n)}
  if wt(e,base,s)>1<<base || D(base,r[0],r[1],r[2])<r[3] {err++} }
 return fmt.Sprintf("e=%d q=%d m=%d nodes=%d base states=%d errors=%d",e,q,m,visited,leaves,err)}
func main(){ switch os.Args[1]{
 case "thr": for e:=1;e<=2;e++ { fmt.Print("e=",e," q=5..14:"); m:=1; for q:=5;q<=14;q++ { for { r:=-1; if e==2 {r=D(q,0,m+1,0)} else {r=D(q,0,0,m+1)}; if r<0 {break}; m++}; fmt.Print(" ",m) }; fmt.Println() }
   fmt.Print("e=3 q=7..13:"); m:=1; for q:=7;q<=13;q++ { for D(q,m+1,0,0)>=0 {m++}; fmt.Print(" ",m)}; fmt.Println()
 case "base": // all e=2 states at level 10 a<=2,b<=60,wt<=1024 ; control a 3..18
   bad,tot:=0,0; out,_:=os.Create(os.Args[2]); short:=map[int]int{}
   for a:=0;a<=18;a++ { for b:=0;b<=93;b++ { cp:=1024-56*a-11*b; if cp<0 {break}; d:=D(10,0,a,b); fmt.Fprintln(out,a,b,d); if a<=2&&b<=60 {tot++; if d<cp {bad++}}; if d<cp {short[a]++} }}
   out.Close(); fmt.Println("base a<=2,b<=60: pairs",tot,"not full",bad,"; short pairs by a:",short)
 case "ver": for _,f:=range os.Args[2:] { fmt.Println(verify(f,-1)); r:=0; for i:=0;i<20;i++ { s:=verify(f,i); if !strings.HasSuffix(s,"errors=0") {r++}}; fmt.Println("   single-query mutations rejected",r,"of 20") }
 case "st": v:=[]int{}; for _,t:=range os.Args[2:] {x,_:=strconv.Atoi(t);v=append(v,x)}; fmt.Println(D(v[0],v[1],v[2],v[3]))
 case "enum": // admissible patterns of the first two queries (Lemma 4.1): e q m
   v:=[]int{}; for _,t:=range os.Args[2:] {x,_:=strconv.Atoi(t);v=append(v,x)}; e,q,m:=v[0],v[1],v[2]; j:=q-2; H:=1<<(q-1); Q:=1<<j; cnt:=0; xs:=0
   A,B,C:=V(e,j),V(e-1,j),0; if e>=2 {C=V(e-2,j)}; A0,B0:=V(e,q-1),V(e-1,q-1); CC:=0; if e>=3 {CC=V(e-3,j)}
   for x:=0;x<m;x++ { if x*A0+(m-x)*B0>H||(m-x)*A0+x*B0>H {continue}; xs++
    for s:=0;s<=x;s++ { for t:=0;t<=m-1-x;t++ { k:=x-s; if t<k {k=t}
     yy:=(s+k)*A+(x-s-k+t-k)*B+(m-x-t)*C; if yy>Q {continue}
     // NO after YES: F2 hit costs one: s->1, x-s->0, t->2, rest->1
     yn:=(x-s)*A+(s+m-x-t)*B+t*C
     _ = CC
     // mism classes on YES-NO: F1\F2:0; F1&F2:1; rest outside:1; t:2
     if yn<=Q {cnt++; if cnt<=3 {fmt.Println("  pattern",x,s,t)}} }}}
   fmt.Println("e,q,m",v,"root sizes",xs,"patterns",cnt)
 }}
