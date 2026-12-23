package main

import "fmt"

// chain game, two lies: a=(0,0) b0=(0,1) b1=(1,0) c0=(0,2) c1=(1,1) c2=(2,0); k=#YES capped at 3
type cs struct{ a, b0, b1, c0, c1, c2, k int }

var cmemo = map[uint64]bool{}
var cnodes int

func (s cs) cnt() (int, int, int) {
	x0, x1, x2 := s.a, s.b0+s.b1, s.c0+s.c1+s.c2
	switch s.k { case 0: x0++; case 1: x1++; case 2: x2++ }
	return x0, x1, x2
}
func (s cs) wt(j int) int { x, y, z := s.cnt(); return x*v2(j) + y*(j+1) + z }
func (s cs) key(j int) uint64 {
	if s.c0 > 2047 || s.c1 > 2047 || s.c2 > 2047 || s.b0 > 255 || s.b1 > 255 || s.a > 127 { panic("key") }
	r := uint64(j)
	for _, p := range [][2]int{{s.k, 2}, {s.a, 7}, {s.b0, 8}, {s.b1, 8}, {s.c0, 11}, {s.c1, 11}, {s.c2, 11}} { r = r<<uint(p[1]) | uint64(p[0]) }
	return r
}
func k1(k int) int { if k < 3 { return k + 1 }; return 3 }
// order 0..n starting from the clamp of t
func near(n, t int, f func(int) bool) bool {
	if t < 0 { t = 0 }
	if t > n { t = n }
	if f(t) { return true }
	for d := 1; d <= n; d++ {
		if t+d <= n && f(t+d) { return true }
		if t-d >= 0 && f(t-d) { return true }
	}
	return false
}
func (s cs) kids(w, x, y, z int) (cs, cs) {
	switch w {
	case 0:
		return cs{x, s.a - x, y, s.b0, s.b1 - y, z, k1(s.k)}, cs{s.a - x, s.b0, s.b1 - y + x, s.c0, s.c1, s.c2 - z + y, s.k}
	case 1:
		return cs{s.a, x, s.b1, s.b0 - x, y, s.c2, k1(s.k)}, cs{0, s.b0 - x, s.a, s.c0, s.c1 - y + x, s.b1, s.k}
	}
	return cs{s.a, s.b0, s.b1, x, s.c1, s.c2, k1(s.k)}, cs{0, 0, s.a, s.c0 - x, s.b0, s.b1, s.k}
}
func cwin(s cs, j int) bool {
	x0, x1, x2 := s.cnt()
	if x0+x1+x2 <= 1 { return true }
	if j == 0 || !uwon(j, x0, x1, x2) { return false }
	key := s.key(j)
	if r, ok := cmemo[key]; ok { return r }
	cnodes++
	j1 := j - 1
	half := 1 << j1
	try := func(w, x, y, z int) bool {
		p, q := s.kids(w, x, y, z)
		if p.wt(j1) > half || q.wt(j1) > half { return false }
		// smaller weight child last
		return cwin(q, j1) && cwin(p, j1)
	}
	r := false
	// s=0
	r = near(s.a, (s.a+1)/2, func(x int) bool {
		return near(s.b1, s.b1/2, func(y int) bool {
			p, q := s.kids(0, x, y, 0)
			d := q.wt(j1) - p.wt(j1) // z balances: each z moves d by -2
			// z range by weight limits
			if p.wt(j1) > half { return false }
			return near(s.c2, d/2, func(z int) bool { return try(0, x, y, z) })
		})
	})
	if !r {
		r = near(s.b0, s.b0/2, func(x int) bool {
			p, q := s.kids(1, x, 0, 0)
			if p.wt(j1) > half { return false }
			d := q.wt(j1) - p.wt(j1)
			return near(s.c1, d/2, func(y int) bool { return try(1, x, y, 0) })
		})
	}
	if !r {
		p, q := s.kids(2, 0, 0, 0)
		if p.wt(j1) <= half { r = near(s.c0, (q.wt(j1)-p.wt(j1))/2, func(x int) bool { return try(2, x, 0, 0) }) }
	}
	cmemo[key] = r
	return r
}

func chainThresholds(J int) {
	for q := 5; q <= J; q++ {
		cmemo = map[uint64]bool{}
		cnodes = 0
		m := 1
		for cwin(cs{a: m}, q) { m++ }
		u := 1
		for uwon(q, u+1, 0, 0) { u++ }
		fmt.Printf("q=%d chain max n+1 = %d  Ulam max m = %d  vol=%d nodes=%d\n", q, m, u, (1<<q)/v2(q), cnodes)
	}
}

func base(J, T int) {
	tot, lost := 0, 0
	V := v2(J)
	for k := 0; k <= 3; k++ {
		e := cs{k: k}.wt(J)
		for a := 0; e+a*V <= T; a++ {
			for b0 := 0; e+a*V+b0*(J+1) <= T; b0++ {
				if k < 1 && b0 > 0 { break }
				for b1 := 0; ; b1++ {
					r := T - e - a*V - (b0+b1)*(J+1)
					if r < 0 { break }
					for c0 := 0; c0 <= r; c0++ {
						if k < 2 && c0 > 0 { break }
						for c1 := 0; c0+c1 <= r; c1++ {
							if k < 1 && c1 > 0 { break }
							tot++
							s := cs{a, b0, b1, c0, c1, r - c0 - c1, k}
							if !cwin(s, J) { lost++; if lost < 6 { fmt.Println("LOST", s) } }
						}
					}
				}
			}
		}
	}
	fmt.Printf("base level %d weight filled to %d: %d states, %d lost, memo %d\n", J, T, tot, lost, len(cmemo))
}

// balanced sweep from q+1 questions to level 8: elements by increasing layer, inside a layer by decreasing weight, first minimum taken
func sweepKids(s cs, j int) (cs, cs) {
	best := 1 << 60
	var bp, bq cs
	j1 := j - 1
	cons := func(w, x, y, z int) {
		p, q := s.kids(w, x, y, z)
		m := p.wt(j1)
		if q.wt(j1) > m { m = q.wt(j1) }
		if m < best { best = m; bp, bq = p, q }
	}
	for x := 0; x <= s.a; x++ { cons(0, x, 0, 0) }
	for y := 0; y <= s.b1; y++ { cons(0, s.a, y, 0) }
	for z := 0; z <= s.c2; z++ { cons(0, s.a, s.b1, z) }
	for x := 0; x <= s.b0; x++ { cons(1, x, 0, 0) }
	for y := 0; y <= s.c1; y++ { cons(1, s.b0, y, 0) }
	for x := 0; x <= s.c0; x++ { cons(2, x, 0, 0) }
	mu := j1 * (j1 - 1) / 2
	if j1 > mu { mu = j1 }
	if mu < 1 { mu = 1 }
	if 2*best > s.wt(j)+mu { panic("Lemma 3.1 fails") }
	return bp, bq
}
func sweep() {
	for q := 12; q <= 17; q++ {
		m := (1 << q) / v2(q)
		cur := map[cs]bool{{a: m - 1}: true}
		for j := q + 1; j > 8; j-- {
			nx := map[cs]bool{}
			for s := range cur { p, r := sweepKids(s, j); nx[p] = true; nx[r] = true }
			cur = nx
		}
		mx := 0
		for s := range cur { if s.wt(8) > mx { mx = s.wt(8) } }
		for s := range cur { if s.wt(8) == mx { fmt.Println("  e.g.", s); break } }
		fmt.Printf("q=%d m=%d states at level 8: %d max weight %d\n", q, m, len(cur), mx)
	}
}
