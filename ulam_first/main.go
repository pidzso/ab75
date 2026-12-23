// Renyi-Ulam game for e = 2 and e = 3 lies (class-count states).
// usage: ulam_first thr2 T | cross2 L | cross3 L | base2 L A B | conv2 T | win e q m T [FILE]
// "win" reports wins only; won=false means that this search found no strategy.
// State at level l (questions left): counts of objects with 0,1,..,e lies used.
// Weight of an object with u lies used: V_{e-u}(l). Level 0: won iff at most one object.
// Tables: e=2: M2[l][a][b] = largest c with (a,b,c) won at level l (-1: none).
//         e=3: M3[l][a][b][c] = largest d with (a,b,c,d) won at level l (-1: none).
// Recursion (z = number of last-class objects in the query is eliminated):
//   e=2: max over x,y of M(l-1,x,a-x+y)+M(l-1,a-x,x+b-y)-b, provided M1>=b-y, M2>=y.
//   e=3: max over x,y,z of M(l-1,x,a-x+y,b-y+z)+M(l-1,a-x,x+b-y,y+c-z)-c, provided M1>=c-z, M2>=z.
package main

import (
	"fmt"
	"math/big"
	"os"
	"sort"
	"strconv"
)

func binom(n, k int64) int64 {
	if k < 0 || n < k {
		return 0
	}
	r := int64(1)
	for i := int64(0); i < k; i++ {
		r = r * (n - i) / (i + 1)
	}
	return r
}
func V(r int, l int) int64 {
	s := int64(0)
	for i := 0; i <= r; i++ {
		s += binom(int64(l), int64(i))
	}
	return s
}

// ---------- e = 2 ----------
var M2 [][][]int64
var A2max []int
var B2max [][]int

func m2(l, a, b int) int64 {
	if a < 0 || b < 0 {
		return -1
	}
	if a > A2max[l] {
		return -1
	}
	if b > B2max[l][a] {
		return -1
	}
	return M2[l][a][b]
}

func build2(T int) {
	M2 = make([][][]int64, T+1)
	A2max = make([]int, T+1)
	B2max = make([][]int, T+1)
	for l := 0; l <= T; l++ {
		P := int64(1) << uint(l)
		A2max[l] = int(P / V(2, l))
		B2max[l] = make([]int, A2max[l]+1)
		M2[l] = make([][]int64, A2max[l]+1)
		for a := 0; a <= A2max[l]; a++ {
			B2max[l][a] = int((P - int64(a)*V(2, l)) / V(1, l))
			M2[l][a] = make([]int64, B2max[l][a]+1)
			for b := 0; b <= B2max[l][a]; b++ {
				vol := P - int64(a)*V(2, l) - int64(b)*V(1, l)
				var best int64 = -1
				if l == 0 {
					if a+b <= 1 {
						best = int64(1 - a - b)
					}
				} else {
					for x := 0; x <= a; x++ {
						for y := 0; y <= b; y++ {
							c1 := m2(l-1, x, a-x+y)
							if c1 < int64(b-y) {
								continue
							}
							c2 := m2(l-1, a-x, x+b-y)
							if c2 < int64(y) {
								continue
							}
							v := c1 + c2 - int64(b)
							if v > best {
								best = v
							}
						}
					}
				}
				if best > vol {
					fmt.Println("ERROR above volume", l, a, b, best, vol)
				}
				M2[l][a][b] = best
			}
		}
	}
}

// plain boolean recursion over all splits (for cross-check, small levels)
var memoB map[[4]int]bool

func brute2(l, a, b, c int) bool {
	if l == 0 {
		return a+b+c <= 1
	}
	if int64(a)*V(2, l)+int64(b)*V(1, l)+int64(c) > int64(1)<<uint(l) {
		return false
	}
	k := [4]int{l, a, b, c}
	if v, ok := memoB[k]; ok {
		return v
	}
	res := false
	for x := 0; x <= a && !res; x++ {
		for y := 0; y <= b && !res; y++ {
			for z := 0; z <= c && !res; z++ {
				if brute2(l-1, x, a-x+y, b-y+z) && brute2(l-1, a-x, x+b-y, y+c-z) {
					res = true
				}
			}
		}
	}
	memoB[k] = res
	return res
}

// ---------- e = 3 ----------
var M3 [][][][]int64
var A3max []int

func m3(l, a, b, c int) int64 {
	if a < 0 || b < 0 || c < 0 || l < 0 {
		return -1
	}
	if a >= len(M3[l]) {
		return -1
	}
	if b >= len(M3[l][a]) {
		return -1
	}
	if c >= len(M3[l][a][b]) {
		return -1
	}
	return M3[l][a][b][c]
}

func build3(T int) {
	M3 = make([][][][]int64, T+1)
	for l := 0; l <= T; l++ {
		P := int64(1) << uint(l)
		v3, v2, v1 := V(3, l), V(2, l), V(1, l)
		am := int(P / v3)
		M3[l] = make([][][]int64, am+1)
		for a := 0; a <= am; a++ {
			r1 := P - int64(a)*v3
			bm := int(r1 / v2)
			M3[l][a] = make([][]int64, bm+1)
			for b := 0; b <= bm; b++ {
				r2 := r1 - int64(b)*v2
				cm := int(r2 / v1)
				M3[l][a][b] = make([]int64, cm+1)
				for c := 0; c <= cm; c++ {
					vol := r2 - int64(c)*v1
					var best int64 = -1
					if l == 0 {
						if a+b+c <= 1 {
							best = int64(1 - a - b - c)
						}
					} else {
						for x := 0; x <= a; x++ {
							for y := 0; y <= b; y++ {
								for z := 0; z <= c; z++ {
									d1 := m3(l-1, x, a-x+y, b-y+z)
									if d1 < int64(c-z) {
										continue
									}
									d2 := m3(l-1, a-x, x+b-y, y+c-z)
									if d2 < int64(z) {
										continue
									}
									v := d1 + d2 - int64(c)
									if v > best {
										best = v
									}
								}
							}
						}
					}
					if best > vol {
						fmt.Println("ERROR3 above volume", l, a, b, c, best, vol)
					}
					M3[l][a][b][c] = best
				}
			}
		}
	}
}

var memoB3 map[[5]int]bool

func brute3(l, a, b, c, d int) bool {
	if l == 0 {
		return a+b+c+d <= 1
	}
	if int64(a)*V(3, l)+int64(b)*V(2, l)+int64(c)*V(1, l)+int64(d) > int64(1)<<uint(l) {
		return false
	}
	k := [5]int{l, a, b, c, d}
	if v, ok := memoB3[k]; ok {
		return v
	}
	res := false
	for x := 0; x <= a && !res; x++ {
		for y := 0; y <= b && !res; y++ {
			for z := 0; z <= c && !res; z++ {
				for w := 0; w <= d && !res; w++ {
					if brute3(l-1, x, a-x+y, b-y+z, c-z+w) && brute3(l-1, a-x, x+b-y, y+c-z, z+d-w) {
						res = true
					}
				}
			}
		}
	}
	memoB3[k] = res
	return res
}

// ---------- top-down search (wins only; a "false" is heuristic) ----------
// state vector s[0..e], level l. Uses tables at l <= T.
type key struct {
	l int
	s [4]int64
}

var memoS map[key]bool
var strat map[key][4]int64
var T2, T3 int
var E int
var nodes int64

func weight(l int, s [4]int64) *big.Int {
	w := new(big.Int)
	for u := 0; u <= E; u++ {
		w.Add(w, new(big.Int).Mul(big.NewInt(s[u]), big.NewInt(V(E-u, l))))
	}
	return w
}

func tableWin(l int, s [4]int64) bool {
	if E == 2 {
		if s[0] > 1<<20 || s[1] > 1<<30 {
			return false
		}
		return m2(l, int(s[0]), int(s[1])) >= s[2]
	}
	if s[0] > 1<<20 || s[1] > 1<<20 || s[2] > 1<<30 {
		return false
	}
	return m3(l, int(s[0]), int(s[1]), int(s[2])) >= s[3]
}

func children(s [4]int64, q [4]int64) ([4]int64, [4]int64) {
	var Y, N [4]int64
	for u := 0; u <= E; u++ {
		Y[u] += q[u]
		N[u] += s[u] - q[u]
		if u+1 <= E {
			Y[u+1] += s[u] - q[u]
			N[u+1] += q[u]
		}
	}
	return Y, N
}

func win(l int, s [4]int64) bool {
	nodes++
	T := T2
	if E == 3 {
		T = T3
	}
	if l <= T {
		return tableWin(l, s)
	}
	P := new(big.Int).Lsh(big.NewInt(1), uint(l))
	if weight(l, s).Cmp(P) > 0 {
		return false
	}
	k := key{l, s}
	if v, ok := memoS[k]; ok {
		return v
	}
	memoS[k] = false
	// candidates: near-halves of classes 0..e-1 with offsets; last class chosen to balance
	off := []int64{0, 1, -1, 2, -2, 3, -3}
	half := P.Int64() / 2
	_ = half
	var res bool
	var tryq func(u int, q [4]int64) bool
	tryq = func(u int, q [4]int64) bool {
		if u == E {
			// choose last class count to balance: D = sum (2q_u - s_u) C(l-1, E-u)
			var D int64
			for v := 0; v < E; v++ {
				D += (2*q[v] - s[v]) * binom(int64(l-1), int64(E-v))
			}
			// last class difference coefficient 1: total D + (2w - s_E)
			c := s[E]
			// want 2w - c close to -D
			w0 := (c - D) / 2
			for _, dw := range []int64{0, 1, -1, 2, -2} {
				w := w0 + dw
				if w < 0 || w > c {
					continue
				}
				q[E] = w
				Y, N := children(s, q)
				if win(l-1, Y) && win(l-1, N) {
					strat[key{l, s}] = q
					return true
				}
			}
			// clamp extremes
			for _, w := range []int64{0, c} {
				q[E] = w
				Y, N := children(s, q)
				if win(l-1, Y) && win(l-1, N) {
					strat[key{l, s}] = q
					return true
				}
			}
			return false
		}
		base := s[u] / 2
		if u >= 1 {
			// greedy compensation: make classes < u plus this class nearly balanced
			var Dp int64
			for v := 0; v < u; v++ {
				Dp += (2*q[v] - s[v]) * binom(int64(l-1), int64(E-v))
			}
			coef := binom(int64(l-1), int64(E-u))
			base = (s[u]*coef - Dp) / (2 * coef)
		}
		for _, o := range off {
			x := base + o
			if x < 0 || x > s[u] {
				continue
			}
			q[u] = x
			if tryq(u+1, q) {
				return true
			}
		}
		return false
	}
	res = tryq(0, [4]int64{})
	memoS[k] = res
	return res
}

func main() {
	mode := os.Args[1]
	switch mode {
	case "thr2": // thresholds e=2 up to T
		T, _ := strconv.Atoi(os.Args[2])
		build2(T)
		for q := 1; q <= T; q++ {
			best := 0
			for m := 0; m <= A2max[q]; m++ {
				if m2(q, m, 0) >= 0 {
					best = m
				}
			}
			fmt.Printf("e=2 q=%d maxwon=%d vol=%d\n", q, best, (int64(1)<<uint(q))/V(2, q))
		}
	case "cross2":
		L, _ := strconv.Atoi(os.Args[2])
		build2(L)
		memoB = map[[4]int]bool{}
		n, bad := 0, 0
		for l := 0; l <= L; l++ {
			for a := 0; a <= 10; a++ {
				for b := 0; b <= 30; b++ {
					for c := 0; c <= 100; c++ {
						t := brute2(l, a, b, c)
						u := m2(l, a, b) >= int64(c)
						n++
						if t != u {
							bad++
						}
					}
				}
			}
		}
		fmt.Println("cross2 states", n, "mismatches", bad)
	case "thr3":
		T, _ := strconv.Atoi(os.Args[2])
		build3(T)
		for q := 1; q <= T; q++ {
			best := 0
			for m := 0; m < len(M3[q]); m++ {
				if m3(q, m, 0, 0) >= 0 {
					best = m
				}
			}
			fmt.Printf("e=3 q=%d maxwon=%d vol=%d\n", q, best, (int64(1)<<uint(q))/V(3, q))
		}
	case "cross3":
		L, _ := strconv.Atoi(os.Args[2])
		build3(L)
		memoB3 = map[[5]int]bool{}
		n, bad := 0, 0
		for l := 0; l <= L; l++ {
			for a := 0; a <= 4; a++ {
				for b := 0; b <= 8; b++ {
					for c := 0; c <= 16; c++ {
						for d := 0; d <= 40; d++ {
							t := brute3(l, a, b, c, d)
							u := m3(l, a, b, c) >= int64(d)
							n++
							if t != u {
								bad++
							}
						}
					}
				}
			}
		}
		fmt.Println("cross3 states", n, "mismatches", bad)
	case "base2": // Proposition 7.3: level L, a<=A, b<=B: does M2 equal the volume?
		L, _ := strconv.Atoi(os.Args[2])
		A, _ := strconv.Atoi(os.Args[3])
		B, _ := strconv.Atoi(os.Args[4])
		build2(L)
		P := int64(1) << uint(L)
		bad := 0
		for a := 0; a <= A; a++ {
			for b := 0; b <= B; b++ {
				vol := P - int64(a)*V(2, L) - int64(b)*V(1, L)
				if vol < 0 {
					continue
				}
				if m2(L, a, b) != vol {
					bad++
					fmt.Println("short", a, b, m2(L, a, b), vol)
				}
			}
		}
		fmt.Println("base2 L", L, "A", A, "B", B, "states below volume:", bad)
	case "conv2": // check of Theorem 5.1(b) for s < C(q-1,2)
		T, _ := strconv.Atoi(os.Args[2])
		build2(T)
		viol, cnt := 0, 0
		for q := 5; q <= T; q++ {
			P := int64(1) << uint(q)
			for m := 1; int64(m)*V(2, q) <= P; m++ {
				s := P - int64(m)*V(2, q)
				if s >= binom(int64(q-1), 2) {
					continue
				}
				cnt++
				won := m2(q, m, 0) >= 0
				h := int64(m / 2)
				var d int64
				if h%2 == 1 && q%4 == 3 {
					d = int64(q - 2)
				} else if h%2 == 1 && q%2 == 0 {
					d = int64(q-2) / 2
				}
				pred := m%2 == 0 && s >= 2*d
				if won && !pred {
					viol++
					fmt.Println("VIOLATION", q, m, s)
				}
				fmt.Printf("q=%d m=%d s=%d won=%v condition=%v\n", q, m, s, won, pred)
			}
		}
		fmt.Println("conv2 cases", cnt, "violations", viol)
	case "win": // win e q m [T]
		E, _ = strconv.Atoi(os.Args[2])
		q, _ := strconv.Atoi(os.Args[3])
		m, _ := strconv.ParseInt(os.Args[4], 10, 64)
		T, _ := strconv.Atoi(os.Args[5])
		if E == 2 {
			T2 = T
			build2(T)
		} else {
			T3 = T
			build3(T)
		}
		memoS = map[key]bool{}
		strat = map[key][4]int64{}
		r := win(q, [4]int64{m, 0, 0, 0})
		fmt.Printf("e=%d q=%d m=%d won=%v nodes=%d memo=%d T=%d\n", E, q, m, r, nodes, len(memoS), T)
		if len(os.Args) > 6 && r {
			f, _ := os.Create(os.Args[6])
			fmt.Fprintf(f, "%d %d %d %d\n", E, q, m, T)
			lines := []string{}
			for k, v := range strat {
				lines = append(lines, fmt.Sprintf("%d %d %d %d %d %d %d %d %d\n", k.l, k.s[0], k.s[1], k.s[2], k.s[3], v[0], v[1], v[2], v[3]))
			}
			sort.Strings(lines)
			for _, x := range lines {
				fmt.Fprint(f, x)
			}
			f.Close()
		}
	}
}
