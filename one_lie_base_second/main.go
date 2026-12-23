// One lie, second program for the levels j <= 8 of Proposition 6.6: chain game solved directly, all states of weight<=2^j+2, levels 0..8, three phases
package main
// phase 0: no YES yet (a counts the empty set); 1: one YES (o counts it); 2: two or more YES. No arguments.
import ("fmt")
const L=8
type key struct{j,p,a int}
var memo=map[key]bool{}
func P(j,p,a int)bool{
 if j*a+p>1<<j {return false}
 if j<=3 {return true}
 k:=key{j,p,a}; if v,ok:=memo[k];ok{return v}
 h:=1<<(j-1); var r bool
 if p>=h {r=P(j-1,a+p-h,a)} else {x:=a-(h-p)/(j-1); if x<0{x=0}; r=P(j-1,a,x)}
 memo[k]=r; return r}
func X(j,a,b,o int)bool{return j>=6&&a==7&&b<=5&&o==(1<<j)-7*j-12}
var W [L+1][3][][][]bool // [j][phase][a][b][o]
func cap_(j int)int{return 1<<j+2}
func win(j,ph,a,b,o int)bool{
 if (j+1)*a+b+o>cap_(j){return false} // children weights add up to the parent weight: overweight is lost
 return W[j][ph][a][b][o]}
func solve(j,ph,a,b,o int)bool{
 if j==0 {return a+b+o<=1}
 xm:=a; if ph==0 {xm=a-1}
 yp:=ph+1; if yp>2{yp=2}
 for x:=0;x<=xm;x++{for y:=0;y<=b;y++{
  if win(j-1,yp,x,y,a-x)&&win(j-1,ph,a-x,b-y+x,o){return true}}}
 if ph>0 {gm:=o; if ph==1{gm=o-1}
  for g:=0;g<=gm;g++{ if win(j-1,2,a,b,g)&&win(j-1,ph,0,a,o-g){return true}}}
 return false}
func main(){
 for j:=0;j<=L;j++{
  C:=cap_(j); var n,mis,exc,won,over [3]int; ctrl:=0
  for ph:=0;ph<3;ph++{
   W[j][ph]=make([][][]bool,C/(j+1)+1)
   for a:=range W[j][ph]{ R:=C-(j+1)*a; W[j][ph][a]=make([][]bool,R+1)
    for b:=0;b<=R;b++{ W[j][ph][a][b]=make([]bool,R-b+1)
     for o:=0;o<=R-b;o++{
      if ph==0&&(o>0||a<1){continue}
      if ph==1&&o<1{continue}
      w:=solve(j,ph,a,b,o); W[j][ph][a][b][o]=w
      n[ph]++; if w{won[ph]++}
      wt:=(j+1)*a+b+o<=1<<j; if !wt{over[ph]++}
      base:=wt&&P(j,a+o,a); ex:=ph>0&&X(j,a,b,o)
      if base&&ex{exc[ph]++}
      if w!=(base&&!ex){mis[ph]++; if mis[ph]<4{fmt.Println("MISMATCH",j,ph,a,b,o,w)}}
      if w!=wt {ctrl++}
     }}}}
  fmt.Println("level",j,"states",n,"won",won,"overweight",over,"exceptional",exc,"mismatches",mis,"| control: mismatches with weight alone",ctrl)
 }
}
