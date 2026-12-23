package main

import ("fmt"; "os"; "strconv"; "time")

// Two lies, second programs. usage: two_lie_solver_second ulam | chain Q | base LEVEL WEIGHT | sweep | relax n q CUTOFF SECONDS
func main() {
	a := func(i int) int { x, _ := strconv.Atoi(os.Args[i]); return x }
	t := time.Now()
	buildU(12)
	fmt.Println("Ulam table", time.Since(t).Round(time.Millisecond))
	switch os.Args[1] {
	case "ulam":
		for q := 5; q <= 12; q++ { u := 1; for uwon(q, u+1, 0, 0) { u++ }; fmt.Println("q", q, "max m", u) }
		fmt.Println("(16) at 10:", uwon(10, 16, 0, 0), " at 9:", uwon(9, 16, 0, 0))
		fmt.Println("9 clean at 9:", uwon(9, 9, 0, 0), "8:", uwon(9, 8, 0, 0), "| 5 clean at 8:", uwon(8, 5, 0, 0), "4:", uwon(8, 4, 0, 0))
		fmt.Println("(4,12,0) at 8:", uwon(8, 4, 12, 0), "max x2 for (4,0..12):", U[8][4])
		fmt.Println("(1,78,3003) at 12:", uwon(12, 1, 78, 3003), "(1,78,3004):", uwon(12, 1, 78, 3004))
	case "chain": chainThresholds(a(2))
	case "base": base(a(2), a(3))
	case "sweep": sweep()
	case "relax": relax(a(2), a(3), a(4), a(5))
	}
	fmt.Println("time", time.Since(t).Round(time.Millisecond))
}
