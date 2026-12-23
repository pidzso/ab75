package main

// two-lie Ulam game: U[j][x0][x1] = max x2 with (x0,x1,x2) won with j questions, -1 lost
var U [][][]int32

func v2(j int) int { return 1 + j + j*(j-1)/2 }
func ugetmax(j, x0, x1 int) int {
	if x0 >= len(U[j]) || x1 >= len(U[j][x0]) { return -1 }
	return int(U[j][x0][x1])
}
func uwon(j, x0, x1, x2 int) bool { return ugetmax(j, x0, x1) >= x2 }
func buildU(J int) {
	U = make([][][]int32, J+1)
	U[0] = [][]int32{{1, 0}, {0}}
	for j := 1; j <= J; j++ {
		m0 := (1 << j) / v2(j)
		U[j] = make([][]int32, m0+1)
		for x0 := 0; x0 <= m0; x0++ {
			m1 := ((1 << j) - x0*v2(j)) / (j + 1)
			U[j][x0] = make([]int32, m1+1)
			for x1 := 0; x1 <= m1; x1++ {
				best := -1
				lim := (1 << j) - x0*v2(j) - x1*(j+1)
				for p0 := 0; p0 <= x0 && best < lim; p0++ {
					for p1 := 0; p1 <= x1; p1++ {
						a := ugetmax(j-1, p0, p1+x0-p0) - (x1 - p1)
						if a < 0 { continue }
						b := ugetmax(j-1, x0-p0, x1-p1+p0) - p1
						if b < 0 { continue }
						if a+b > best { best = a + b }
					}
				}
				U[j][x0][x1] = int32(best)
			}
		}
	}
}
