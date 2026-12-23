# Exact-integer evaluation of the hypotheses of Theorem E, and of the condition s >= 2 Delta of Theorem C(a), for e lies.
# Usage: python slack_conditions.py count E QMAX  -> list/count of q <= QMAX meeting the hypotheses of Theorem E with L_e(m) = q
#        python slack_conditions.py check E Q M   -> all conditions for one (q, m), plus an enumeration of the first two queries (Lemma 4.1)
#        python slack_conditions.py delta         -> formula (3) for Delta against brute force
import sys
from math import comb

def V(e, j):
    return sum(comb(j, i) for i in range(e + 1)) if e >= 0 else 0

def G(e, j):
    return V(e, j) - 2 * V(e - 1, j)

def L(e, m):
    q = 0
    while m * V(e, q) > 2 ** q:
        q += 1
    return q

def slack(e, q, m):
    """Return dict with the hypotheses of Theorem E for A_e(m-1) > q."""
    s = 2 ** q - m * V(e, q)
    j = q - 2
    C, Cp = comb(j, e), comb(j, e - 1)
    h2 = m // 2
    d = {"s": s, "G": G(e, j), "Cq1": comb(q - 1, e), "even": m % 2 == 0}
    d["s_ok"] = 0 <= s < min(d["G"], d["Cq1"])
    d["overload"] = h2 * V(e, j) > 2 ** j
    # residue: min over integer s1 in [0, h2] of |(2 s1 - h2) C - h2 Cp|
    t = h2 * (C + Cp)  # (2 s1 - h2) C - h2 Cp = 2 s1 C - t
    best = None
    s1c = t // (2 * C)
    for s1 in (s1c - 1, s1c, s1c + 1, 0, h2):
        if 0 <= s1 <= h2:
            v = abs(2 * s1 * C - t)
            best = v if best is None else min(best, v)
    d["mindist"] = best
    d["resid_ok"] = best > s
    d["L"] = L(e, m)
    d["all"] = d["even"] and d["s_ok"] and d["overload"] and d["resid_ok"] and d["L"] == q
    return d

def delta2(h, q):
    """Least |D| at the second question of the two-lie Ulam game from (h, h, 0) at level q-1 (Section 7.1)."""
    if h % 2 == 0 or q % 4 == 1:
        return 0
    if q % 4 == 3:
        return q - 2
    return (q - 2) // 2

def delta2_brute(h, q):
    C = comb(q - 2, 2)
    best = None
    for x in range(h + 1):
        # best y for this x: minimise |(2x-h)C + (2y-h)(q-2)|
        A = (2 * x - h) * C
        yc = (h * (q - 2) - A) // (2 * (q - 2))
        for y in (yc - 1, yc, yc + 1, yc + 2):
            if 0 <= y <= h:
                v = abs(A + (2 * y - h) * (q - 2))
                best = v if best is None else min(best, v)
    return best

def lemmaR_literal(e, q, m):
    """Enumerate root size x and second YES-branch query (s1 in F1, t outside) and test the weight conditions of Lemma 4.1."""
    s = 2 ** q - m * V(e, q)
    j = q - 2
    Gj = G(e, j)
    found = []
    for x in range(m):  # F1 is a set of singletons, x <= n = m-1
        WY = x * V(e, q - 1) + (m - x) * V(e - 1, q - 1)
        WN = m * V(e, q) - WY
        if WY > 2 ** (q - 1) or WN > 2 ** (q - 1):
            continue
        for s1 in range(x + 1):
            for t in range(m - x):  # the empty set is never in a query: t <= m-1-x
                k = min(x - s1, t)
                WYY = s1 * V(e, j) + (x - s1) * V(e - 1, j) + t * V(e - 1, j) + (m - x - t) * V(e - 2, j)
                WYN = WY - WYY
                if WYY + k * Gj <= 2 ** j and WYN <= 2 ** j:
                    found.append((x, s1, t))
    return s, found

if __name__ == "__main__":
    mode = sys.argv[1]
    e = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    if mode == "count":
        QMAX = int(sys.argv[3])
        hits = []
        for q in range(4, QMAX + 1):
            mt = 2 ** q // V(e, q)
            for m in (mt, mt - 1, mt - 2):
                if m < 4:
                    continue
                d = slack(e, q, m)
                if d["all"]:
                    rec = (q, m, d["s"])
                    if e == 2:
                        h = m // 2
                        rec = rec + (h % 2, delta2(h, q), d["s"] >= 2 * delta2(h, q))
                    hits.append(rec)
        print("e=%d q<=%d hits=%d" % (e, QMAX, len(hits)))
        for lim in (100, 200, 399, 500, 1000, 2000):
            if lim <= QMAX:
                print(" q<=%d: %d" % (lim, sum(1 for r in hits if r[0] <= lim)), end="")
                if e == 2:
                    print("  with s>=2Delta: %d" % sum(1 for r in hits if r[0] <= lim and r[5]), end="")
                print()
        for r in hits:
            if r[0] <= 120:
                print(" ", r)
        print("all q:", [r[0] for r in hits])
        if e == 2:
            print("q with s>=2Delta and q>=50:", sum(1 for r in hits if r[5] and r[0] >= 50))
            print("q<50 with s>=2Delta:", [(r[0], r[1]) for r in hits if r[5] and r[0] < 50])
    elif mode == "check":
        q = int(sys.argv[3]); m = int(sys.argv[4])
        d = slack(e, q, m)
        print("e=%d q=%d m=%d" % (e, q, m), d)
        if m <= 20000:
            s, found = lemmaR_literal(e, q, m)
            print("admissible patterns of the first two queries:", len(found), found[:5])
    elif mode == "delta":
        bad = 0
        for q in range(6, 60):
            for h in range(q, q + 40):
                if delta2(h, q) != delta2_brute(h, q):
                    bad += 1
        print("delta2 formula vs brute, q in 6..59, h in q..q+39: mismatches", bad)
