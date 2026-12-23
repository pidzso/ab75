package main

import ("fmt"; "sort"; "math/bits"; "time")

type cl struct { n, m uint16; c int }
type rs struct { k int; cl []cl }

func mis(n, m uint16) int { return bits.OnesCount16(n) + bits.OnesCount16(m) }

// static loss: some disjoint family is Ulam-lost
func slost(s rs, j int) bool {
	var x [3]int
	for _, c := range s.cl { x[mis(c.n, c.m)] += c.c }
	if s.k <= 2 { x[s.k]++ }
	if !uwon(j, x[0], x[1], x[2]) { return true }
	w := [4]int{v2(j), j + 1, 1, 0}
	for mode := 0; mode < 2; mode++ {
		f := append([]cl(nil), s.cl...)
		y := x
		for {
			bd, bi, bk := -1<<30, -1, -1
			for i := range f {
				if f[i].c == 0 { continue }
				mi := mis(f[i].n, f[i].m)
				for k := i; k < len(f); k++ {
					if f[k].c == 0 || (k == i && f[i].c < 2) { continue }
					mk := mis(f[k].n, f[k].m)
					r := mis(f[i].n|f[k].n, f[i].m&f[k].m)
					if r > 2 || r >= mi && r >= mk { continue }
					d := w[r] - w[mi] - w[mk]
					if mode == 1 { if r != 0 || mi == 0 || mk == 0 { continue }; d = 100000 + d }
					if d > bd { bd, bi, bk = d, i, k }
				}
			}
			if bi < 0 || bd < 0 { break }
			a, b := f[bi], f[bk]
			f[bi].c--; f[bk].c--
			y[mis(a.n, a.m)]--; y[mis(b.n, b.m)]--
			n, m := a.n|b.n, a.m&b.m
			y[mis(n, m)]++
			ok := false
			for i := range f { if f[i].n == n && f[i].m == m { f[i].c++; ok = true; break } }
			if !ok { f = append(f, cl{n, m, 1}) }
			if !uwon(j, y[0], y[1], y[2]) { return true }
		}
	}
	return false
}

var rmemo map[string]bool
var cutoff int
var rnodes int
var deadline time.Time

func canon(s rs) rs { sort.Slice(s.cl, func(i, j int) bool { a, b := s.cl[i], s.cl[j]; if a.n != b.n { return a.n < b.n }; return a.m < b.m }); return s }

// relabel bits by profile so that equivalent histories often coincide
func key(s rs, j int) string {
	type pr struct{ b int; p string }
	var ps []pr
	for b := 0; b < 14; b++ {
		var l []string
		for _, c := range s.cl { if (c.n|c.m)>>b&1 == 1 { l = append(l, fmt.Sprint(c.n>>b&1, bits.OnesCount16(c.n), bits.OnesCount16(c.m), c.c)) } }
		if l == nil { continue }
		sort.Strings(l)
		ps = append(ps, pr{b, fmt.Sprint(l)})
	}
	sort.SliceStable(ps, func(a, b int) bool { return ps[a].p < ps[b].p })
	re := func(x uint16) uint16 { var r uint16; for i, p := range ps { r |= (x >> p.b & 1) << i }; return r }
	t := rs{s.k, nil}
	for _, c := range s.cl { t.cl = append(t.cl, cl{re(c.n), re(c.m), c.c}) }
	return fmt.Sprint(j, canon(t))
}

// rlost = true is a proof that the state is lost for every strategy; q0 = depth index of the next query
func rlost(s rs, j, d int) bool {
	if slost(s, j) { return true }
	if j <= cutoff { return false }
	k := key(s, j)
	if r, ok := rmemo[k]; ok { return r }
	rnodes++
	if rnodes%64 == 0 && time.Now().After(deadline) { panic("timeout") }
	j1 := j - 1
	pick := make([]int, len(s.cl))
	var x [4]int
	for _, c := range s.cl { x[mis(c.n, c.m)] += c.c }
	ey, en := [4]int{}, [4]int{}
	if s.k <= 2 { en[s.k] = 1; ey[s.k+1] = 1 }
	var okq []([]int)
	var rec func(i int, p [4]int)
	rec = func(i int, p [4]int) {
		if i == len(s.cl) {
			if !uwon(j1, p[0]+ey[0], p[1]+x[0]-p[0]+ey[1], p[2]+x[1]-p[1]+ey[2]) { return }
			if !uwon(j1, x[0]-p[0]+en[0], x[1]-p[1]+p[0]+en[1], x[2]-p[2]+p[1]+en[2]) { return }
			okq = append(okq, append([]int(nil), pick...))
			return
		}
		mi := mis(s.cl[i].n, s.cl[i].m)
		for t := 0; t <= s.cl[i].c; t++ {
			pick[i] = t
			q := p; q[mi] += t
			if q[0]*v2(j1)+q[1]*(j1+1)+q[2] > 1<<j1 { break }
			rec(i+1, q)
		}
		pick[i] = 0
	}
	rec(0, [4]int{})
	child := func(p []int, yes bool) rs {
		r := rs{k: s.k}
		if yes { r.k++; if r.k > 3 { r.k = 3 } }
		for i, c := range s.cl {
			in, out := cl{c.n, c.m, p[i]}, cl{c.n, c.m, c.c - p[i]}
			if yes { out.m |= 1 << d } else { in.n |= 1 << d }
			for _, z := range []cl{in, out} { if z.c > 0 && mis(z.n, z.m) <= 2 { r.cl = append(r.cl, z) } }
		}
		return r
	}
	type cand struct{ y, n rs }
	var cs2 []cand
	for _, p := range okq {
		y := child(p, true)
		if slost(y, j1) { continue }
		n := child(p, false)
		if slost(n, j1) { continue }
		cs2 = append(cs2, cand{y, n})
	}
	res := true
	for _, c := range cs2 {
		if rlost(c.y, j1, d+1) || rlost(c.n, j1, d+1) { continue }
		res = false
		break
	}
	rmemo[k] = res
	return res
}
func relax(n, q, cut, secs int) {
	rmemo = map[string]bool{}; cutoff = cut; rnodes = 0
	deadline = time.Now().Add(time.Duration(secs) * time.Second)
	t := time.Now()
	defer func() { if e := recover(); e != nil { fmt.Println("n", n, "q", q, "cutoff", cut, "UNDECIDED:", e, "nodes", rnodes) } }()
	r := rlost(rs{0, []cl{{0, 0, n}}}, q, 0)
	fmt.Println("n", n, "q", q, "cutoff level", cut, "proved lost:", r, "nodes", rnodes, time.Since(t).Round(time.Millisecond))
}
