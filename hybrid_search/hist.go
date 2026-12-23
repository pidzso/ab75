// The game with arbitrary queries by element histories, used by hyb.go for the last levels.
// Element = (N = set of NO queries hit, M = set of YES queries missed); mism(E) = |union N| + |intersection M|, E nonempty.
// mode keep: exact true game. mode drop: singletons with mism>2 are deleted (a relaxation: LOSS stays a proof of loss).
package main

import (
	"fmt"
	"math/bits"
	"os"
	"sort"
	"strconv"
	"strings"
)

type El struct{ N, M uint16 }
type St struct { // els sorted
	e   [34]El
	n   int8
	emp int8
}
type Key struct {
	s St
	j int8
}

var names []int
var memo = map[Key]int8{}
var ulamC [16][40][40]int
var nodes int
var drop bool
var chainAbove = 99
var maxCand = 0

func v2(j int) int { return 1 + j + j*(j-1)/2 }
func wt(m, j int) int {
	switch m {
	case 0:
		return v2(j)
	case 1:
		return j + 1
	case 2:
		return 1
	}
	return 0
}
func initU() {
	for a := 0; a < 40; a++ {
		for b := 0; b < 40; b++ {
			ulamC[0][a][b] = -1
			if a+b <= 1 {
				ulamC[0][a][b] = 1 - a - b
			}
		}
	}
	for j := 1; j < 16; j++ {
		for a := 0; a < 40; a++ {
			for b := 0; b < 40; b++ {
				best := -1
				if a*v2(j)+b*(j+1) <= 1<<j {
					for x := 0; x <= a; x++ {
						for y := 0; y <= b; y++ {
							if a-x+y > 39 || x+b-y > 39 {
								best = 1 << j // unknown: treat as won (sound)
								continue
							}
							Z := ulamC[j-1][x][a-x+y] - (b - y)
							W := ulamC[j-1][a-x][x+b-y] - y
							if Z >= 0 && W >= 0 && Z+W > best {
								best = Z + W
							}
						}
					}
				}
				ulamC[j][a][b] = best
			}
		}
	}
}
func mm(N, M uint16) int { return bits.OnesCount16(N) + bits.OnesCount16(M) }

// necessary condition: disjoint families (greedy merging) must be Ulam-won
func refuted(s *St, j int) (bool, int) {
	var g [34]El
	var c [50]int
	k := int(s.n)
	c[s.emp]++
	tot := wt(int(s.emp), j)
	for i := 0; i < k; i++ {
		g[i] = s.e[i]
		m := mm(g[i].N, g[i].M)
		c[m]++
		tot += wt(m, j)
	}
	for {
		if tot > 1<<j || c[0] > 39 || c[1] > 39 || c[2] > ulamC[j][c[0]][c[1]] {
			return true, tot
		}
		bg, bi, bk := 0, -1, -1
		for i := 0; i < k; i++ {
			mi := mm(g[i].N, g[i].M)
			if mi == 0 {
				continue
			}
			for l := i + 1; l < k; l++ {
				ml := mm(g[l].N, g[l].M)
				if ml == 0 {
					continue
				}
				m := mm(g[i].N|g[l].N, g[i].M&g[l].M)
				gain := wt(m, j)*4 - wt(mi, j)*4 - wt(ml, j)*4
				if m > 2 {
					continue
				}
				if gain > bg {
					bg, bi, bk = gain, i, l
				}
			}
		}
		if bi < 0 {
			return false, tot
		}
		mi, ml := mm(g[bi].N, g[bi].M), mm(g[bk].N, g[bk].M)
		g[bi] = El{g[bi].N | g[bk].N, g[bi].M & g[bk].M}
		m := mm(g[bi].N, g[bi].M)
		c[mi]--
		c[ml]--
		c[m]++
		tot += wt(m, j) - wt(mi, j) - wt(ml, j)
		g[bk] = g[k-1]
		k--
	}
}

// some nonempty alive E avoiding element x (x=-1: none avoided)?
func aliveAvoid(s *St, x int) bool {
	var all uint16
	for i := 0; i < int(s.n); i++ {
		all |= s.e[i].N
	}
	idx := []int{}
	for i := 0; i < 16; i++ {
		if all>>i&1 == 1 {
			idx = append(idx, i)
		}
	}
	try := func(U uint16) bool {
		M := uint16(0xffff)
		var u uint16
		any := false
		for i := 0; i < int(s.n); i++ {
			if i != x && s.e[i].N&^U == 0 {
				M &= s.e[i].M
				u |= s.e[i].N
				any = true
			}
		}
		return any && mm(u, M) <= 2
	}
	if try(0) {
		return true
	}
	for a := range idx {
		if try(1 << idx[a]) {
			return true
		}
		for b := 0; b < a; b++ {
			if try(1<<idx[a] | 1<<idx[b]) {
				return true
			}
		}
	}
	return false
}
func terminal(s *St) bool {
	if !aliveAvoid(s, -1) {
		return true
	}
	if s.emp <= 2 {
		return false
	}
	for x := 0; x < int(s.n); x++ {
		if (x == 0 || s.e[x] != s.e[x-1]) && !aliveAvoid(s, x) {
			return true
		}
	}
	return false
}

func hsh(v uint64) uint64 {
	v ^= v >> 29
	v *= 0xBF58476D1CE4E5B9
	v ^= v >> 32
	v *= 0x94D049BB133111EB
	return v ^ v>>31
}
func canon(s *St) {
	n := int(s.n)
	k := 0
	for i := 0; i < n; i++ {
		e := s.e[i]
		if bits.OnesCount16(e.N) > 2 || drop && mm(e.N, e.M) > 2 {
			continue
		}
		s.e[k] = e
		k++
	}
	for i := k; i < n; i++ {
		s.e[i] = El{}
	}
	n = k
	s.n = int8(k)
	var ec [34]uint64
	var nc, mc [16]uint64
	for r := 0; r < 3; r++ {
		for q := 0; q < 16; q++ {
			nc[q], mc[q] = 0, 0
		}
		for i := 0; i < n; i++ {
			h := hsh(ec[i] + 12345)
			for x := s.e[i].N; x != 0; x &= x - 1 {
				nc[bits.TrailingZeros16(x)] += h
			}
			for x := s.e[i].M; x != 0; x &= x - 1 {
				mc[bits.TrailingZeros16(x)] += h
			}
		}
		for i := 0; i < n; i++ {
			h := uint64(0)
			for x := s.e[i].N; x != 0; x &= x - 1 {
				h += hsh(nc[bits.TrailingZeros16(x)] + 77)
			}
			for x := s.e[i].M; x != 0; x &= x - 1 {
				h += hsh(mc[bits.TrailingZeros16(x)] + 999)
			}
			ec[i] = h
		}
	}
	rel := func(c *[16]uint64) [16]int {
		id := []int{}
		for q := 0; q < 16; q++ {
			if c[q] != 0 {
				id = append(id, q)
			}
		}
		sort.Slice(id, func(a, b int) bool { return c[id[a]] < c[id[b]] })
		var r [16]int
		for i, q := range id {
			r[q] = i
		}
		return r
	}
	rn, rm := rel(&nc), rel(&mc)
	for i := 0; i < n; i++ {
		var N, M uint16
		for x := s.e[i].N; x != 0; x &= x - 1 {
			N |= 1 << rn[bits.TrailingZeros16(x)]
		}
		for x := s.e[i].M; x != 0; x &= x - 1 {
			M |= 1 << rm[bits.TrailingZeros16(x)]
		}
		s.e[i] = El{N, M}
	}
	es := s.e[:n]
	sort.Slice(es, func(a, b int) bool {
		if es[a].N != es[b].N {
			return es[a].N < es[b].N
		}
		return es[a].M < es[b].M
	})
	if s.emp > 3 {
		s.emp = 3
	}
}
func freeBit(s *St, no bool) uint16 {
	var a uint16
	for i := 0; i < int(s.n); i++ {
		if no {
			a |= s.e[i].N
		} else {
			a |= s.e[i].M
		}
	}
	return ^a & (a + 1)
}

// returns 1 win, 0 loss
func win(s St, j int) int8 {
	k := Key{s, int8(j)}
	if v, ok := memo[k]; ok {
		return v
	}
	if terminal(&s) {
		memo[k] = 1
		return 1
	}
	if j == 0 {
		return 0
	}
	nodes++
	cs := moves(s, j)
	res := int8(0)
	for i, c := range cs {
		if maxCand > 0 && i >= maxCand {
			break
		}
		if c.wa < c.wb {
			if win(c.b, j-1) == 1 && win(c.a, j-1) == 1 {
				res = 1
				break
			}
		} else if win(c.a, j-1) == 1 && win(c.b, j-1) == 1 {
			res = 1
			break
		}
	}
	memo[k] = res
	return res
}

type C struct {
	a, b   St
	wa, wb int
	f      []int
}

func moves(s St, j int) []C {
	n := int(s.n)
	var st, cnt []int
	for i := 0; i < n; i++ {
		if i > 0 && s.e[i] == s.e[i-1] {
			cnt[len(cnt)-1]++
		} else {
			st = append(st, i)
			cnt = append(cnt, 1)
		}
	}
	// live types first
	T := len(st)
	h := 1 << (j - 1)
	fn, fm := freeBit(&s, true), freeBit(&s, false)
	f := make([]int, T)
	var cs []C
	seen := map[[2]St]bool{}
	var rec func(t, wy, wn int)
	rec = func(t, wy, wn int) {
		if wy > h || wn > h {
			return
		}
		if t == T {
			if j > chainAbove {
				for q := uint16(1); q != 0; q <<= 1 {
					sub, sup, used := true, true, false
					for i := 0; i < T; i++ {
						e := s.e[st[i]]
						if e.M&q != 0 {
							used = true
						}
						if mm(e.N, e.M) > 2 {
							continue
						}
						if f[i] > 0 && e.M&q != 0 {
							sub = false
						}
						if f[i] < cnt[i] && e.M&q == 0 {
							sup = false
						}
					}
					if used && !sub && !sup {
						return
					}
				}
			}
			a, b := s, s
			a.emp++
			for i := 0; i < T; i++ {
				for x := 0; x < cnt[i]; x++ {
					if x < f[i] {
						b.e[st[i]+x].N |= fn
					} else {
						a.e[st[i]+x].M |= fm
					}
				}
			}
			canon(&a)
			canon(&b)
			ra, wa := refuted(&a, j-1)
			if ra {
				return
			}
			rb, wb := refuted(&b, j-1)
			if rb {
				return
			}
			if seen[[2]St{a, b}] {
				return
			}
			seen[[2]St{a, b}] = true
			cs = append(cs, C{a, b, wa, wb, append([]int{}, f...)})
			return
		}
		m := mm(s.e[st[t]].N, s.e[st[t]].M)
		p, q := wt(m, j-1), wt(m+1, j-1)
		for x := 0; x <= cnt[t]; x++ {
			f[t] = x
			rec(t+1, wy+x*p+(cnt[t]-x)*q, wn+x*q+(cnt[t]-x)*p)
		}
		f[t] = 0
	}
	rec(0, wt(int(s.emp)+1, j-1), wt(int(s.emp), j-1))
	sort.SliceStable(cs, func(a, b int) bool { return max(cs[a].wa, cs[a].wb) < max(cs[b].wa, cs[b].wb) })
	return cs
}

// dump the winning tree with real element names: line "path : query" or "path = answer"
func dump(fl *os.File, h []El, emp, j, ky, kn int, path string) {
	toSt := func(h []El, emp int) St {
		var s St
		s.n = int8(len(h))
		s.emp = int8(emp)
		copy(s.e[:], h)
		canon(&s)
		return s
	}
	s := toSt(h, emp)
	var raw St
	raw.n = int8(len(h))
	raw.emp = s.emp
	copy(raw.e[:], h)
	if terminal(&raw) {
		// answer
		if !aliveAvoid(&raw, -1) {
			fmt.Fprintln(fl, path+"= 0")
			return
		}
		for x := range h {
			if !aliveAvoid(&raw, x) {
				fmt.Fprintf(fl, "%s= %d\n", path, names[x])
				return
			}
		}
	}
	// search a query on the raw state, grouped by equal history (dead elements by N kept as separate types)
	groups := map[El][]int{}
	var keys []El
	for i, e := range h {
		if _, ok := groups[e]; !ok {
			keys = append(keys, e)
		}
		groups[e] = append(groups[e], i)
	}
	var F []int
	var rec func(t int) bool
	rec = func(t int) bool {
		if t == len(keys) {
			in := map[int]bool{}
			for _, i := range F {
				in[i] = true
			}
			a, b := append([]El{}, h...), append([]El{}, h...)
			for i := range h {
				if in[i] {
					b[i].N |= 1 << kn
				} else {
					a[i].M |= 1 << ky
				}
			}
			sa, sb := toSt(a, emp+1), toSt(b, emp)
			ra, _ := refuted(&sa, j-1)
			rb, _ := refuted(&sb, j-1)
			if !ra && !rb && win(sa, j-1) == 1 && win(sb, j-1) == 1 {
				q := []string{}
				for i := range h {
					if in[i] {
						q = append(q, strconv.Itoa(names[i]))
					}
				}
				fmt.Fprintln(fl, path+": "+strings.Join(q, ","))
				dump(fl, a, emp+1, j-1, ky+1, kn, path+"Y")
				dump(fl, b, emp, j-1, ky, kn+1, path+"N")
				return true
			}
			return false
		}
		g := groups[keys[t]]
		L := len(F)
		if bits.OnesCount16(keys[t].N) > 2 {
			return rec(t + 1)
		}
		for x := 0; x <= len(g); x++ {
			F = append(F[:L], g[:x]...)
			if rec(t + 1) {
				return true
			}
		}
		F = F[:L]
		return false
	}
	if !rec(0) {
		fmt.Println("DUMP FAILED at", path)
	}
}
