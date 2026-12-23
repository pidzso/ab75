// Chain game for e <= 3 lies: searches for a winning chain strategy for n+1 = M objects with Q questions and writes the table (state -> query).
// usage: three_lie_search e M Q FILE CAPLOW CAPHIGH LEVEL (at most CAPLOW queries per state are tried, CAPHIGH from LEVEL on). Only wins are claimed.
package main

import (
	"bufio"
	"fmt"
	"os"
	"sort"
	"strconv"
)

const NC = 10 // classes for e<=3

var E int
var cls [][2]int // index -> (i,m)
var idx [5][5]int
var Vt [4][64]int64 // Vt[l][j] = V_l(j) for l=0..3
var calls int64
var capLow, capHigh, JH int = 40, 40, 99

type St struct {
	C [NC]int32
	K int8
	J int8
}

type Q struct {
	S int8
	D [NC]int32 // chosen counts per class index (only layer S classes nonzero)
}

var memo = map[St]bool{}
var strat = map[St]Q{}

func V(l int, j int) int64 {
	if l < 0 {
		return 0
	}
	return Vt[l][j]
}

func weight(s *St, j int) int64 {
	var w int64
	for c := range cls {
		i, m := cls[c][0], cls[c][1]
		w += int64(s.C[c]) * V(E-i-m, j)
	}
	if int(s.K) <= E {
		w += V(E-int(s.K), j)
	}
	return w
}

func alive(s *St) int64 {
	var a int64
	for c := range cls {
		a += int64(s.C[c])
	}
	if int(s.K) <= E {
		a++
	}
	return a
}

func children(s *St, q *Q) (St, St) {
	var y, n St
	y.J, n.J = s.J-1, s.J-1
	y.K = s.K + 1
	if int(y.K) > E+1 {
		y.K = int8(E + 1)
	}
	n.K = s.K
	S := int(q.S)
	for c := range cls {
		i, m := cls[c][0], cls[c][1]
		cnt := s.C[c]
		if cnt == 0 {
			continue
		}
		in := int32(0)
		if m < S {
			in = cnt
		} else if m == S {
			in = q.D[c]
		}
		out := cnt - in
		// YES: in keep, out -> m+1
		y.C[c] += in
		if out > 0 && i+m+1 <= E {
			y.C[idx[i][m+1]] += out
		}
		// NO: in -> i+1, out keep
		if in > 0 && i+1+m <= E {
			n.C[idx[i+1][m]] += in
		}
		n.C[c] += out
	}
	return y, n
}

func solve(s St) bool {
	j := int(s.J)
	if alive(&s) <= 1 {
		return true
	}
	if j == 0 || weight(&s, j) > int64(1)<<uint(j) {
		return false
	}
	if v, ok := memo[s]; ok {
		return v
	}
	calls++
	cands := candidates(&s)
	res := false
	for _, q := range cands {
		y, n := children(&s, &q)
		if solve(y) && solve(n) {
			res = true
			strat[s] = q
			break
		}
	}
	memo[s] = res
	return res
}

type cq struct {
	q  Q
	mx int64
}

func candidates(s *St) []Q {
	j := int(s.J)
	half := int64(1) << uint(j-1)
	maxS := E
	if int(s.K) < maxS {
		maxS = int(s.K)
	}
	var out []cq
	seen := map[Q]bool{}
	add := func(q Q) {
		if seen[q] {
			return
		}
		seen[q] = true
		y, n := children(s, &q)
		wy, wn := weight(&y, j-1), weight(&n, j-1)
		if wy <= half && wn <= half {
			mx := wy
			if wn > mx {
				mx = wn
			}
			out = append(out, cq{q, mx})
		}
	}
	for S := 0; S <= maxS; S++ {
		var lc []int
		prod := 1
		for c := range cls {
			if cls[c][1] == S && s.C[c] > 0 {
				lc = append(lc, c)
				prod *= int(s.C[c]) + 1
				if prod > 1<<30 {
					prod = 1 << 30
				}
			}
		}
		if prod <= 3000 {
			var rec func(p int, q Q)
			rec = func(p int, q Q) {
				if p == len(lc) {
					add(q)
					return
				}
				c := lc[p]
				for d := int32(0); d <= s.C[c]; d++ {
					q.D[c] = d
					rec(p+1, q)
				}
			}
			var q Q
			q.S = int8(S)
			rec(0, q)
			continue
		}
		sweepCands(s, S, lc, add)
		// heuristic: the largest-count class f balances, others near half
		f := lc[0]
		for _, c := range lc {
			if s.C[c] > s.C[f] {
				f = c
			}
		}
		var fr []int
		for _, c := range lc {
			if c != f {
				fr = append(fr, c)
			}
		}
		var rec func(p int, q Q)
		rec = func(p int, q Q) {
			if p == len(fr) {
				// choose d_f balancing: compute D with d_f = 0, slope 2*C(j-1,l)
				q.D[f] = 0
				y, n := children(s, &q)
				D := weight(&y, j-1) - weight(&n, j-1)
				i, m := cls[f][0], cls[f][1]
				l := E - i - m
				slope := 2 * (V(l, j-1) - V(l-1, j-1))
				if slope <= 0 {
					return
				}
				t := -D / slope
				for dd := t - 2; dd <= t+2; dd++ {
					if dd >= 0 && dd <= int64(s.C[f]) {
						q.D[f] = int32(dd)
						add(q)
					}
				}
				return
			}
			c := fr[p]
			lo, hi := s.C[c]/2-4, (s.C[c]+1)/2+4
			if s.C[c] <= 20 {
				lo, hi = 0, s.C[c]
			}
			if lo < 0 {
				lo = 0
			}
			if hi > s.C[c] {
				hi = s.C[c]
			}
			for d := lo; d <= hi; d++ {
				q.D[c] = d
				rec(p+1, q)
			}
		}
		var q Q
		q.S = int8(S)
		rec(0, q)
	}
	sort.Slice(out, func(a, b int) bool { return out[a].mx < out[b].mx })
	cp := capLow
	if j >= JH {
		cp = capHigh
	}
	if len(out) > cp {
		out = out[:cp]
	}
	res := make([]Q, len(out))
	for i := range out {
		res[i] = out[i].q
	}
	return res
}

func main() {
	E, _ = strconv.Atoi(os.Args[1])
	M, _ := strconv.Atoi(os.Args[2])
	Qn, _ := strconv.Atoi(os.Args[3])
	for i := 0; i <= E; i++ {
		for m := 0; i+m <= E; m++ {
			idx[i][m] = len(cls)
			cls = append(cls, [2]int{i, m})
		}
	}
	for l := 0; l <= 3; l++ {
		for j := 0; j < 64; j++ {
			var v, b int64 = 0, 1
			for i := 0; i <= l && i <= j; i++ {
				if i > 0 {
					b = b * int64(j-i+1) / int64(i)
				}
				v += b
			}
			Vt[l][j] = v
		}
	}
	if len(os.Args) > 7 {
		capLow, _ = strconv.Atoi(os.Args[5])
		capHigh, _ = strconv.Atoi(os.Args[6])
		JH, _ = strconv.Atoi(os.Args[7])
	}
	var root St
	root.C[idx[0][0]] = int32(M - 1)
	root.K = 0
	root.J = int8(Qn)
	ok := solve(root)
	fmt.Printf("e=%d M=%d Q=%d chainwin=%v states=%d winning=%d\n", E, M, Qn, ok, len(memo), len(strat))
	if ok && len(os.Args) > 4 {
		f, _ := os.Create(os.Args[4])
		w := bufio.NewWriter(f)
		fmt.Fprintf(w, "%d %d %d\n", E, M, Qn)
		lines := []string{}
		for s, q := range strat {
			x := ""
			for c := 0; c < len(cls); c++ {
				x += fmt.Sprintf("%d ", s.C[c])
			}
			x += fmt.Sprintf("%d %d | %d", s.K, s.J, q.S)
			for c := 0; c < len(cls); c++ {
				x += fmt.Sprintf(" %d", q.D[c])
			}
			lines = append(lines, x)
		}
		sort.Strings(lines)
		for _, x := range lines {
			fmt.Fprintln(w, x)
		}
		w.Flush()
		f.Close()
	}
}
