package main

import (
	"fmt"
	"os"
	"strconv"
	"strings"
)

// real-element strategy tree of a hybrid win
func won(j int, c [6]int, emp int) bool {
	if emp > 3 {
		emp = 3
	}
	return M(j, c[0], c[1], c[2], c[3], c[4], emp) >= c[5]
}

// class index of (i,m): 0 (0,0) 1 (0,1) 2 (1,0) 3 (0,2) 4 (1,1) 5 (2,0), -1 dead
func cls(i, m int) int {
	switch {
	case i+m > 2:
		return -1
	case i+m == 0:
		return 0
	case i+m == 1:
		return 1 + i
	}
	return 3 + i
}

func hdump(fl *os.File, h []El, emp, j, ky, kn int, path string) {
	n := len(h)
	pop := func(e El) (int, int) { return mm(e.N, 0), mm(0, e.M) }
	if j == L {
		var hh []El
		names = nil
		for x, e := range h {
			if mm(e.N, e.M) <= 2 {
				hh = append(hh, e)
				names = append(names, x+1)
			}
		}
		dump(fl, hh, emp, j, ky, kn, path)
		return
	}
	for s := 0; s < 3; s++ {
		// members of each class at position s
		var pool [3][]int
		sz := [3]int{}
		for x, e := range h {
			i, m := pop(e)
			if m == s && i+m <= 2 {
				pool[i] = append(pool[i], x)
			}
		}
		for i := range pool {
			sz[i] = len(pool[i])
		}
		for x := 0; x <= sz[0]; x++ {
			for y := 0; y <= sz[1]; y++ {
				for z := 0; z <= sz[2]; z++ {
					in := make([]bool, n)
					for v, e := range h {
						if _, m := pop(e); m < s {
							in[v] = true
						}
					}
					for i, k := range []int{x, y, z} {
						for _, v := range pool[i][:k] {
							in[v] = true
						}
					}
					a, b := append([]El{}, h...), append([]El{}, h...)
					var ca, cb [6]int
					for v := range h {
						if in[v] {
							b[v].N |= 1 << kn
						} else {
							a[v].M |= 1 << ky
						}
						if c := cls(pop(a[v])); c >= 0 {
							ca[c]++
						}
						if c := cls(pop(b[v])); c >= 0 {
							cb[c]++
						}
					}
					if won(j-1, ca, emp+1) && won(j-1, cb, emp) {
						q := []string{}
						for v := range in {
							if in[v] {
								q = append(q, strconv.Itoa(v+1))
							}
						}
						fmt.Fprintln(fl, path+": "+strings.Join(q, ","))
						hdump(fl, a, emp+1, j-1, ky+1, kn, path+"Y")
						hdump(fl, b, emp, j-1, ky, kn+1, path+"N")
						return
					}
				}
			}
		}
	}
	fmt.Println("HDUMP FAILED", path)
}
func treeMain() {
	L, _ = strconv.Atoi(os.Args[1])
	q, _ := strconv.Atoi(os.Args[2])
	n, _ := strconv.Atoi(os.Args[3])
	initU()
	if !won(q, [6]int{n, 0, 0, 0, 0, 0}, 0) {
		fmt.Println("not won")
		return
	}
	fl, _ := os.Create(os.Args[4])
	defer fl.Close()
	hdump(fl, make([]El, n), 0, q, 0, 0, "")
	fmt.Println("tree written L", L, "q", q, "n", n)
}
