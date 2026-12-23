# Two lies, all strategies: search for a refutation in the sense of Section 5.2 (Lemma 5.5). usage: python refute_first.py n,q [n,q ...]
# State: Counter of live singleton histories (N, M) with |N|+|M| <= 2, and k = number of YES answers so far (the empty set).
# A state is refuted if some pairwise disjoint family of live sets is lost in the two-lie Ulam game.
import sys, functools, itertools, time
from collections import Counter
V = lambda j: 1 + j + j * (j - 1) // 2
@functools.lru_cache(None)
def U(j, a, b):   # largest number of one-chance objects c such that (a,b,c) is won in Ulam's game, -1 if none
    ub = 2 ** j - a * V(j) - b * (j + 1)
    if ub < 0 or j == 0 or a + b == 0: return max(ub, -1)
    best = -1
    for x in range(a // 2 + 1):            # complement symmetry
        for y in range(b + 1):
            Z = U(j - 1, x, a - x + y); W = U(j - 1, a - x, x + b - y)
            if Z >= b - y and W >= y: best = max(best, Z - (b - y) + W - y)
    return best
size = lambda t: len(t[0]) + len(t[1])
def refuted(st, k, j):
    fam = [t for t, c in st.items() for _ in range(c)]
    v = (V(j), j + 1, 1)
    while True:
        cnt = Counter(map(size, fam)); cnt[k] += 1
        if cnt[2] > U(j, cnt[0], cnt[1]): return True
        best = (0,)
        ts = list(Counter(fam).items())
        for p, (s, c) in enumerate(ts):
            for (t, d) in ts[p:]:
                if s == t: continue           # merging equal histories gains nothing
                m = (s[0] | t[0], s[1] & t[1])
                if size(m) <= 2:
                    g = v[size(m)] - v[size(s)] - v[size(t)]
                    if g > best[0]: best = (g, s, t, m)
        if best[0] <= 0: return False
        fam.remove(best[1]); fam.remove(best[2]); fam.append(best[3])
def norm(st):
    # rename query indices by their degree profile; names carry no meaning
    prof = {}
    for (N, M), c in st.items():
        for tag, S in (('n', N), ('m', M)):
            for q in S: prof.setdefault((tag, q), []).append((len(N), len(M), c))
    order = sorted(prof, key=lambda q: (q[0], sorted(prof[q])))
    name = {q: i for i, q in enumerate(order)}
    out = Counter()
    for (N, M), c in st.items(): out[(frozenset(name['n', q] for q in N), frozenset(name['m', q] for q in M))] += c
    return out
memo = {}
def win(st, k, j):
    key = (frozenset(st.items()), min(k, 3), j)
    if key in memo: return memo[key]
    if sum(st.values()) + (k <= 2) <= 1: return True
    if j == 0: return False
    ts = sorted(st.items(), key=lambda x: size(x[0])); h = 2 ** (j - 1); v = lambda s, i: (V(i), i + 1, 1, 0)[min(3, s)]
    cand = []
    def rec(i, pick, wy, wn):
        if wy > h or wn > h: return
        if i == len(ts): cand.append((max(wy, wn), tuple(pick))); return
        s = size(ts[i][0]); c = ts[i][1]
        for x in range(c + 1): rec(i + 1, pick + [x], wy + x * v(s, j - 1) + (c - x) * v(s + 1, j - 1), wn + x * v(s + 1, j - 1) + (c - x) * v(s, j - 1))
    rec(0, [], v(k + 1, j - 1), v(k, j - 1))
    res = False
    for _, pick in sorted(cand):
        y, n = Counter(), Counter()
        for ((N, M), c), x in zip(ts, pick):
            if x: y[(N, M)] += x
            if c - x: n[(N, M)] += c - x
            if len(N) + len(M) < 2:
                if c - x: y[(N, M | {'new'})] += c - x
                if x: n[(N | {'new'}, M)] += x
        if refuted(y, k + 1, j - 1) or refuted(n, k, j - 1): continue
        if win(norm(y), k + 1, j - 1) and win(norm(n), k, j - 1): res = True; break
    memo[key] = res
    return res
E0 = (frozenset(), frozenset())
for a in sys.argv[1:]:
    n, q = map(int, a.split(',')); t = time.time(); memo.clear()
    s = Counter({E0: n}); r = refuted(s, 0, q)
    print('n', n, 'q', q, 'Ulam lost at root' if r else ('not refuted' if win(s, 0, q) else 'REFUTED: lost for all strategies'), 'states', len(memo), round(time.time() - t, 1), 's', flush=True)
print('Renyi-Ulam game, U(j,a,b) = largest c with (a,b,c) won at level j, -1 = lost for every c: U(8,4,12)', U(8, 4, 12), ' U(9,9,0)', U(9, 9, 0), 'U(8,5,0)', U(8, 5, 0), ' U(10,16,0)', U(10, 16, 0))
