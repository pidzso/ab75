# Section 2.2 and Theorem F: plays the three-lie table on sets. usage: python three_lie_play_on_sets.py FILE PLAYS [control]
# Every query is built as a subset of [n], n = 4095: all elements missed by fewer than s YES-answered queries, and from each class of
# layer s the number of elements that the table gives. Before each query the mismatches of all elements are counted again from the
# queries and answers so far, and the state is looked up in the table. Tested: the YES-answered queries form a chain, every state has
# an entry, and at the end at most one of the n+1 sets (empty set, singletons) is alive. In half of the plays the answers are random; in the
# other half the answer is the one that leaves the larger weight, changed with probability 0.15. The generator has a fixed seed.
# control: the elements of the layers below s are left out of the queries.
import sys, random
from math import comb
f = open(sys.argv[1]); plays = int(sys.argv[2]); control = sys.argv[3:] == ['control']
e, M, Q = map(int, f.readline().split()); n = M - 1
order = [(i, l) for i in range(e + 1) for l in range(e + 1 - i)]     # class (i,l): i NO-answered queries contain y, l YES-answered ones miss it
tab = {}
for line in f:
    a, b = (list(map(int, x.split())) for x in line.split('|'))
    tab[tuple(a[:10]), a[10], a[11]] = b[0], b[1:]
def V(r, j): return sum(comb(j, i) for i in range(r + 1))
def play(rng, heavy):
    hist = []                            # (query, answer)
    for j in range(Q, -1, -1):
        no = [0] * (n + 1); yes = [0] * (n + 1)
        for F, a in hist:
            for y in range(1, n + 1):
                if a and y not in F: yes[y] += 1
                if not a and y in F: no[y] += 1
        k = sum(a for F, a in hist)      # the mismatches of the empty set
        members = {c: [] for c in order}
        for y in range(1, n + 1):
            if no[y] + yes[y] <= e: members[no[y], yes[y]].append(y)
        alive = sum(map(len, members.values())) + (k <= e)
        if alive <= 1: return len(hist)
        assert j > 0, 'more than one object alive at the end'
        key = tuple(len(members[c]) for c in order), min(k, e + 1), j
        assert key in tab, 'no table entry at level %d' % j
        s, num = tab[key]
        F = set() if control else {y for y in range(1, n + 1) if yes[y] < s}
        for c, x in zip(order, num):
            assert x <= len(members[c]) and (c[1] == s or x == 0), 'illegal entry'
            F.update(members[c][:x])
        assert all(B <= F or F <= B for B, a in hist if a), 'the YES-answered queries are not a chain at level %d' % j
        if heavy:
            D = -comb(j - 1, e - k) if k <= e else 0       # weight after YES minus weight after NO, by (6)
            for c in order: D += sum(comb(j - 1, e - sum(c)) * (1 if y in F else -1) for y in members[c])
            a = (D >= 0) != (rng.random() < 0.15)
        else: a = rng.random() < 0.5
        hist.append((F, a))
rng = random.Random(20261222); used = []; bad = 0; first = ''
for p in range(plays):
    try: used.append(play(rng, p >= plays // 2))
    except AssertionError as x: bad += 1; first = first or '; first failure: ' + str(x)
print('plays', plays, 'failed', bad, 'largest number of queries', max(used, default=None), 'REJECTED' + first if bad else 'ACCEPTED')
