// Two lies, Proposition 3.2: is every chain state of weight <= T at level j won? usage: chain_base_first j T
// State (a; b0,b1; c0,c1,c2; emp) at level j. Classes (i,m): i NO-hits, m YES sets missed.
// a=(0,0) b0=(0,1) b1=(1,0) c0=(0,2) c1=(1,1) c2=(2,0); emp = mismatches of the empty set (3 = dead).
// M(j;a,b0,b1,c0,c1,emp) = largest c2 for which the state is won, -1 if none.
package main

import (
	"fmt"
	"os"
	"strconv"
	"time"
)

type S struct{ a, b0, b1, c0, c1 int32; emp, j int8 }

var memo = map[S]int32{}

func v2(j int) int { return 1 + j + j*(j-1)/2 }
func ew(e, j int) int {
	switch e {
	case 0:
		return v2(j)
	case 1:
		return j + 1
	case 2:
		return 1
	}
	return 0
}
func M(j, a, b0, b1, c0, c1, emp int) int {
	if emp > 3 {
		emp = 3
	}
	ub := 1<<j - a*v2(j) - (b0+b1)*(j+1) - c0 - c1 - ew(emp, j)
	if ub < 0 {
		return -1
	}
	if j == 0 {
		return ub
	}
	if a == 0 && b0 == 0 && b1 == 0 && emp >= 2 {
		return ub // only mism-2 objects: they are halved by a chain query
	}
	k := S{int32(a), int32(b0), int32(b1), int32(c0), int32(c1), int8(emp), int8(j)}
	if v, ok := memo[k]; ok {
		return int(v)
	}
	best := -1
	h := 1 << (j - 1)
	// s=0: x of a, y of b1. balance order
	mid := a / 2
search:
	for t := 0; t <= 2*a+1; t++ {
		x := mid + (t+1)/2
		if t%2 == 0 {
			x = mid - t/2
		}
		if x < 0 || x > a {
			continue
		}
		wy := x*v2(j-1) + (a-x)*j + b0 + b1 + ew(emp+1, j-1) // + y*(j-1)
		wn := (a-x)*v2(j-1) + (b0+b1+x)*j + c0 + c1 + ew(emp, j-1)
		if wy > h {
			continue
		}
		for y := 0; y <= b1; y++ {
			if wy+y*(j-1) > h {
				break
			}
			if wn-y*(j-1) > h+0 { // NO: -y*j + y (goes to c2)
				continue
			}
			W := M(j-1, a-x, b0, b1-y+x, c0, c1, emp)
			if W < y {
				// need c2-z+y<=W with z<=c2 ; z=c2 gives y<=W
				continue
			}
			Z := M(j-1, x, a-x, y, b0, b1-y, emp+1)
			if Z < 0 {
				continue
			}
			if Z+W-y > best {
				best = Z + W - y
				if best >= ub {
					break search
				}
			}
		}
	}
	if best < ub { // s=1
		for x := b0; x >= 0; x-- {
			for y := c1; y >= 0; y-- {
				r := M(j-1, a, x, b1, b0-x, y, emp+1)
				if r <= best {
					continue
				}
				if M(j-1, 0, b0-x, a, c0, c1-y+x, emp) >= b1 {
					best = r
				}
				break2 := best >= ub
				if break2 {
					break
				}
			}
		}
	}
	if best < ub { // s=2
		for x := 0; x <= c0; x++ {
			r := M(j-1, a, b0, b1, x, c1, emp+1)
			if r <= best {
				break
			}
			if M(j-1, 0, 0, a, c0-x, b0, emp) >= b1 {
				best = r
				break
			}
		}
	}
	memo[k] = int32(best)
	return best
}

func main() {
	j, _ := strconv.Atoi(os.Args[1])
	T, _ := strconv.Atoi(os.Args[2])
	t0 := time.Now()
	n, bad := 0, 0
	for e := 0; e <= 3; e++ {
		for a := 0; a*v2(j)+ew(e, j) <= T; a++ {
			for b0 := 0; a*v2(j)+ew(e, j)+b0*(j+1) <= T; b0++ {
				for b1 := 0; a*v2(j)+ew(e, j)+(b0+b1)*(j+1) <= T; b1++ {
					r := T - a*v2(j) - ew(e, j) - (b0+b1)*(j+1)
					for c0 := 0; c0 <= r; c0++ {
						for c1 := 0; c0+c1 <= r; c1++ {
							if e == 0 && b0+c0+c1 > 0 || e == 1 && c0 > 0 {
								continue
							}
							n++
							if M(j, a, b0, b1, c0, c1, e) < r-c0-c1 {
								bad++
							}
						}
					}
				}
			}
		}
	}
	fmt.Println("level", j, "T", T, "states", n, "lost", bad, "memo", len(memo), time.Since(t0).Round(time.Millisecond))
}
