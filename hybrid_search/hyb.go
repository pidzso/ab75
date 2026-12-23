// Two lies: search for strategies: chain queries at levels j > L, arbitrary queries at levels <= L.
// usage: hybrid_search L Qmax (table of wins) or hybrid_search L q n TREEFILE (writes the strategy). The level-L state is solved in the true game with the smallest mismatch function
// compatible with the counts (all NO-hits nested, YES misses nested): every win is a win of the real game.
package main

import (
	"fmt"
	"os"
	"strconv"
	"time"
)

var L int
var bmemo = map[S]int32{}

func base(a, b0, b1, c0, c1, emp, ub int) int {
	k := S{int32(a), int32(b0), int32(b1), int32(c0), int32(c1), int8(emp), int8(L)}
	if v, ok := bmemo[k]; ok {
		return int(v)
	}
	r := -1
	for c2 := ub; c2 >= 0; c2-- {
		var s St
		n := 0
		put := func(c int, N, M uint16) {
			for i := 0; i < c; i++ {
				s.e[n] = El{N, M}
				n++
			}
		}
		put(a, 0, 0)
		put(b0, 0, 1)
		put(b1, 1, 0)
		put(c0, 0, 3)
		put(c1, 1, 1)
		put(c2, 3, 0)
		s.n = int8(n)
		s.emp = int8(emp)
		canon(&s)
		if x, _ := refuted(&s, L); x {
			continue
		}
		if win(s, L) == 1 {
			r = c2
			break
		}
	}
	bmemo[k] = int32(r)
	return r
}
type S struct{ a, b0, b1, c0, c1 int32; emp, j int8 }

var cmemo = map[S]int32{}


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
	if j == L {
		return base(a, b0, b1, c0, c1, emp, ub)
	}
	if a == 0 && b0 == 0 && b1 == 0 && emp >= 2 {
		return ub // only mism-2 objects: they are halved by a chain query
	}
	k := S{int32(a), int32(b0), int32(b1), int32(c0), int32(c1), int8(emp), int8(j)}
	if v, ok := cmemo[k]; ok {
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
	cmemo[k] = int32(best)
	return best
}


func main() {
	if len(os.Args) > 4 {
		treeMain()
		return
	}
	L, _ = strconv.Atoi(os.Args[1])
	Q, _ := strconv.Atoi(os.Args[2])
	initU()
	prev := 1
	for q := 5; q <= Q; q++ {
		t0 := time.Now()
		vol := (1 << q) / v2(q)
		miss := []int{}
		for m := prev; m <= vol; m++ {
			if M(q, m-1, 0, 0, 0, 0, 0) >= 0 {
				prev = m
			} else {
				miss = append(miss, m)
				if len(miss) > 6 {
					break
				}
			}
		}
		fmt.Println("L", L, "q", q, "vol", vol, "largest n+1 won", prev, "no win found for", miss, "memo", len(cmemo), "base", len(bmemo), time.Since(t0).Round(time.Millisecond))
	}
}

