# A_e(n) for small n from the definition: the game is played on all subsets E of [n], with every query F at every node.
# A state gives for each E the number of answers that are false for E, capped at e+1. No bound and no lemma of the paper is used.
# The values are compared with Theorem 6.1 (one lie, the recursion (11) with condition (12)) and with the second row of Table 2 (two lies).
# usage: python small_cases_all_sets.py [control]   (control: the values are compared with the volume bound L_e(n+1) instead)
import sys, functools
from math import comb
def exact(n, e):
    subs = range(1 << n); full = (1 << n) - 1
    def labelled(st):                 # is one label right for every alive set?
        c = full; empty = nonempty = False
        for E in subs:
            if st[E] <= e:
                if E: nonempty = True; c &= E
                else: empty = True
        return not nonempty or (not empty and c != 0)
    @functools.lru_cache(None)
    def win(st, j):
        if labelled(st): return True
        if j == 0: return False
        for F in subs:
            if win(tuple(min(e + 1, m + (not E & F)) for E, m in enumerate(st)), j - 1) and \
               win(tuple(min(e + 1, m + (E & F != 0)) for E, m in enumerate(st)), j - 1): return True
        return False
    q = 0
    while not win((0,) * (1 << n), q): q += 1
    return q
def recursion(n):                     # Theorem 6.1
    q = 3
    while True:
        a = b = n + 1; ok = True      # a = x_(k-1), b = x_k
        for k in range(q - 2):
            ok = ok and (q - k) * b + a <= 2 ** (q - k)
            a, b = b, max(0, b - (2 ** (q - k - 1) - a) // (q - k - 1))
        if ok: return q
        q += 1
table2 = {5: 2, 6: 2, 7: 2, 8: 4, 9: 8}     # q: largest n+1 with A_2(n) <= q
def volume(n, e): return next(q for q in range(99) if (n + 1) * sum(comb(q, i) for i in range(e + 1)) <= 2 ** q)
control = sys.argv[1:] == ['control']; bad = 0
for n, e in ((1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (1, 2), (2, 2), (3, 2), (4, 2)):
    a = exact(n, e)
    b = volume(n, e) if control else recursion(n) if e == 1 else min(q for q in table2 if n + 1 <= table2[q])
    bad += a != b
    print('A_%d(%d) = %d,' % (e, n, a), 'volume bound' if control else 'Theorem 6.1' if e == 1 else 'Table 2', b, flush=True)
print('values 9 mismatches', bad, 'REJECTED' if bad else 'ACCEPTED')
