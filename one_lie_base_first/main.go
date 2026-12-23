// One lie: the levels j <= 8 of Proposition 6.6. For every j <= J it solves the chain game directly (boolean, no monotonicity assumed)
// on all states and compares with the criterion: win iff j*a+p+b <= 2^j and P(j,p,a), p=a+o, and the state is not exceptional
// (exceptional: after a YES, j>=6, a=7, b<=5, o=2^j-7j-12).
// kinds: 0 = after a YES, "empty" alive (one of the o objects, never inside a query, so o>=1); 1 = after a YES, empty dead;
// 2 = no YES yet, a counts "empty" (a>=1, inner queries take x<=a-1), o=0.
// usage: one_lie_base_first 8
package main

import ("fmt";"os";"strconv")

func P(j, p, a int) bool {
	if j*a+p > 1<<j { return false }
	if j <= 3 { return true }
	h := 1 << (j - 1)
	if p >= h { return P(j-1, a+p-h, a) }
	x := a - (h-p)/(j-1)
	if x < 0 { x = 0 }
	return P(j-1, a, x)
}

type key struct{ k, a, b, o int }

var win []map[key]bool

func solve(j int, s key) bool {
	k, a, b, o := s.k, s.a, s.b, s.o
	if j == 0 { return a+b+o <= 1 }
	prev := win[j-1]
	xm := a
	if k == 2 { xm = a - 1 }
	yk := 1
	if k == 2 { yk = 0 }
	for x := 0; x <= xm; x++ {
		for y := 0; y <= b; y++ {
			if prev[key{yk, x, y, a - x}] && prev[key{k, a - x, b - y + x, o}] { return true }
		}
	}
	if k == 2 { return false }
	gm := o
	if k == 0 { gm = o - 1 }
	for g := 0; g <= gm; g++ {
		if prev[key{1, a, b, g}] && prev[key{k, 0, a, o - g}] { return true }
	}
	return false
}
func main() {
	J, _ := strconv.Atoi(os.Args[1])
	for j := 0; j <= J; j++ {
		win = append(win, map[key]bool{})
		n, w, bad, lost, ex, sharp := 0, 0, 0, 0, 0, 0
		N := 1<<j + 2 // slightly beyond the weight bound; larger states lose by the weight bound (a sub-state argument)
		for a := 0; a*(j+1) <= N; a++ {
			for b := 0; a*(j+1)+b <= N; b++ {
				for o := 0; a*(j+1)+b+o <= N; o++ {
					for k := 0; k < 3; k++ {
						if k == 0 && o == 0 || k == 2 && (a == 0 || o > 0) { continue }
						s := key{k, a, b, o}
						r := solve(j, s)
						weight := a*(j+1)+b+o <= 1<<j
						exc := k != 2 && j >= 6 && a == 7 && b <= 5 && o == 1<<j-7*j-12 // the exceptional states
						c := weight && P(j, a+o, a) && !exc
						if exc { ex++ }
						if weight && P(j, a+o, a) && !r { sharp++ }
						n++
						if r { w++; win[j][s] = true }
						if weight && !r { lost++ }
						if r != c { bad++; if bad < 5 { fmt.Println("MISMATCH", j, s, r, c) } }
					}
				}
			}
		}
		fmt.Printf("j=%d states=%d won=%d lost_within_weight=%d exceptional=%d mismatches_without_exception=%d mismatches=%d\n", j, n, w, lost, ex, sharp, bad)
	}
}
