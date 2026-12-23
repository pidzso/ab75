# Proposition 7.3: every two-lie Renyi-Ulam state (a, b, c) at level 10
# with a <= 2, b <= 60 and weight a*V(10) + 11*b + c <= 1024 is won. No arguments.
# lastmax(l, a, b) = largest c with (a, b, c) won at level l, -1 if none.
import sys
from functools import lru_cache
from math import comb
sys.setrecursionlimit(10000)
def V(l): return 1 + l + comb(l, 2)
@lru_cache(maxsize=None)
def lastmax(l, a, b):
    if a * V(l) + b * (l + 1) > 2 ** l: return -1
    if l == 0: return 1 - a - b if a + b <= 1 else -1
    best = -1
    for x in range(a + 1):
        for y in range(b + 1):
            m1 = lastmax(l - 1, x, a - x + y)        # YES child: c-part gets (b-y) + z
            if m1 < b - y: continue
            m2 = lastmax(l - 1, a - x, x + b - y)    # NO child: c-part gets y + (c-z)
            if m2 < y: continue
            best = max(best, m1 + m2 - b)
    return best
short = []
for a in range(3):
    for b in range(61):
        vol = 1024 - a * V(10) - 11 * b
        if vol < 0: continue
        if lastmax(10, a, b) != vol: short.append((a, b, lastmax(10, a, b), vol))
print("level 10, a<=2, b<=60: states below volume:", short)
# control: the same test must find short states somewhere (a = 14..18 at level 10)
ctl = [(a, b) for a in range(14, 19) for b in range(0, 30) if 1024 - a * V(10) - 11 * b >= 0 and lastmax(10, a, b) != 1024 - a * V(10) - 11 * b]
print("control a in 14..18, b < 30: short states found:", len(ctl))
