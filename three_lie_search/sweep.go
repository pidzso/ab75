package main

// sweepCands adds candidates in the manner of Lemma 3.1 in layer S: for every order of the layer's classes
// and every crossing position p, classes before p fully in, after p out, class p chosen to balance.
func sweepCands(s *St, S int, lc []int, add func(Q)) {
	j := int(s.J)
	n := len(lc)
	perm := make([]int, n)
	for i := range perm {
		perm[i] = i
	}
	var permute func(k int)
	permute = func(k int) {
		if k == n {
			for p := 0; p < n; p++ {
				var q Q
				q.S = int8(S)
				for t := 0; t < p; t++ {
					c := lc[perm[t]]
					q.D[c] = s.C[c]
				}
				f := lc[perm[p]]
				q.D[f] = 0
				y, nn := children(s, &q)
				D := weight(&y, j-1) - weight(&nn, j-1)
				i, m := cls[f][0], cls[f][1]
				l := E - i - m
				slope := 2 * (V(l, j-1) - V(l-1, j-1))
				if slope <= 0 {
					continue
				}
				t0 := -D / slope
				for dd := t0 - 2; dd <= t0+2; dd++ {
					if dd >= 0 && dd <= int64(s.C[f]) {
						q.D[f] = int32(dd)
						add(q)
					}
				}
			}
			return
		}
		for i := k; i < n; i++ {
			perm[k], perm[i] = perm[i], perm[k]
			permute(k + 1)
			perm[k], perm[i] = perm[i], perm[k]
		}
	}
	permute(0)
}
