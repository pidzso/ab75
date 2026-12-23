# Checks a strategy file of the Renyi-Ulam game written by ulam_first (mode win).
# usage: python ulam_strategy_verify_first.py FILE [control]   (control: the first question gets 3 more objects)
# File: header "e q m T", then lines "l s0 s1 s2 s3 q0 q1 q2 q3" (state at level l, query counts per class).
# Check: from the root state (m,0,..) at level q, follow every query; each child at level > T must have a line,
# each child at level <= T must be won by this script's own table, built here from scratch:
#   won(l, s) at l = 0 iff sum(s) <= 1;
#   for l <= T we compute the largest count of the last class that is still won, by brute force over splits
#   of the other classes (the last-class split is then an interval condition, derived again below).
# Also checks: query counts within 0..s_u, and children computed by the lie-count rule.
import sys
from functools import lru_cache
from math import comb

def V(r, l):
    return sum(comb(l, i) for i in range(r + 1))

path = sys.argv[1]
lines = open(path).read().split("\n")
e, q, m, T = map(int, lines[0].split())
S = {}
for ln in lines[1:]:
    if not ln.strip():
        continue
    v = list(map(int, ln.split()))
    S[(v[0], tuple(v[1:1 + e + 1]))] = tuple(v[5:5 + e + 1])

if sys.argv[2:] == ["control"]:
    k0 = (q, tuple([m] + [0] * e)); S[k0] = (S[k0][0] + 3,) + S[k0][1:]

def children(s, qq):
    Y = [0] * (e + 1); N = [0] * (e + 1)
    for u in range(e + 1):
        Y[u] += qq[u]; N[u] += s[u] - qq[u]
        if u + 1 <= e:
            Y[u + 1] += s[u] - qq[u]; N[u + 1] += qq[u]
    return tuple(Y), tuple(N)

sys.setrecursionlimit(100000)

@lru_cache(maxsize=None)
def lastmax(l, pre):
    # pre = counts of classes 0..e-1; returns the largest last-class count that is won at level l, or -1.
    # Derivation: query takes pre-split p and t of the last class (count c). YES child: last class gets
    # (pre[e-1]-p[e-1]) + t; NO child: last class gets p[e-1] + (c - t). Both must be <= lastmax of the
    # children's first e classes. Feasible t exists iff c <= M1 + M2 - pre[e-1] with M1 >= pre[e-1]-p[e-1], M2 >= p[e-1].
    P = 2 ** l
    w = sum(pre[u] * V(e - u, l) for u in range(e))
    if w > P:
        return -1
    if l == 0:
        return 1 - sum(pre) if sum(pre) <= 1 else -1
    best = -1
    def rec(u, p):
        nonlocal best
        if u == e:
            # first e classes of children
            Yf = [0] * e; Nf = [0] * e
            for v in range(e):
                Yf[v] += p[v]; Nf[v] += pre[v] - p[v]
                if v + 1 < e:
                    Yf[v + 1] += pre[v] - p[v]; Nf[v + 1] += p[v]
            M1 = lastmax(l - 1, tuple(Yf))
            if M1 < pre[e - 1] - p[e - 1]:
                return
            M2 = lastmax(l - 1, tuple(Nf))
            if M2 < p[e - 1]:
                return
            best = max(best, M1 + M2 - pre[e - 1])
            return
        for x in range(pre[u] + 1):
            rec(u + 1, p + [x])
    rec(0, [])
    return min(best, P - w) if best >= 0 else -1

def tablewon(l, s):
    return lastmax(l, tuple(s[:e])) >= s[e]

bad = 0; checked = 0
stack = [(q, tuple([m] + [0] * e))]
seen = set()
while stack:
    l, s = stack.pop()
    if (l, s) in seen:
        continue
    seen.add((l, s))
    if l <= T:
        checked += 1
        if not tablewon(l, s):
            bad += 1; print("leaf not won", l, s)
        continue
    if (l, s) not in S:
        bad += 1; print("missing state", l, s); continue
    qq = S[(l, s)]
    if any(qq[u] < 0 or qq[u] > s[u] for u in range(e + 1)):
        bad += 1; print("illegal query", l, s, qq); continue
    Y, N = children(s, qq)
    stack.append((l - 1, Y)); stack.append((l - 1, N))
print("e=%d q=%d m=%d T=%d internal=%d leaves=%d errors=%d" % (e, q, m, T, len(seen) - checked, checked, bad))
