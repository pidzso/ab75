# Verifies the two-lie strategy trees of a folder (files n<n>_q<q>.txt), reading only the trees.
# usage: python tree_verify_first.py FOLDER [swap]   (swap = control: the two subtrees of the root are exchanged)
# At a leaf, for E nonempty mism(E) = #(NO queries hitting E) + #(YES queries missing E). An alive E hits a set H of at most 2
# NO queries; among the elements hitting no NO query outside H, taking all of them only lowers the YES part. So an alive E
# avoiding x exists iff for some H, |H|<=2, the set G(H,x) = {y != x : y hits only NO queries of H} is nonempty and
# |H'| + #(YES queries missing G) <= 2, H' = NO queries hit by G. Leaf label a is right iff no such E avoids a and the empty set is dead;
# label 0 is right iff no nonempty E is alive.
import sys, itertools, os, re
def run(fn, n, q, swap):
  Q, A = {}, {}
  for l in open(fn):
    l = l.strip('\n')
    if swap and l[0] in 'YN': l = ('N' if l[0] == 'Y' else 'Y') + l[1:]
    if '=' in l: p, a = l.split('='); A[p.strip()] = int(a)
    else: p, f = l.split(':'); Q[p.strip()] = frozenset(int(x) for x in f.split(',') if x.strip())
  def ok(p, a):
    Y = [Q[p[:i]] for i in range(len(p)) if p[i] == 'Y']; N = [Q[p[:i]] for i in range(len(p)) if p[i] == 'N']
    if a and len(Y) <= 2: return False
    X = [x for x in range(1, n + 1) if x != a]
    for r in range(3):
        for H in itertools.combinations(range(len(N)), r):
            G = {y for y in X if all(i in H or y not in S for i, S in enumerate(N))}
            if G and sum(bool(G & N[i]) for i in H) + sum(not (G & S) for S in Y) <= 2: return False
    return True
  full = all((p + 'Y' in Q or p + 'Y' in A) and (p + 'N' in Q or p + 'N' in A) for p in Q) and ('' in Q)
  bad = [p for p, a in A.items() if not ok(p, a)]
  print(fn, 'root subtrees exchanged' if swap else '', 'n', n, 'complete', full, 'depth', max(map(len, A)), '<=', q, 'leaves', len(A), 'bad leaves', len(bad), 'ACCEPTED' if full and not bad and max(map(len, A)) <= q else 'REJECTED')
D = sys.argv[1]
L = sorted((tuple(map(int, re.fullmatch(r'n(\d+)_q(\d+)\.txt', f).groups())), f) for f in os.listdir(D))
for (n, q), f in L: run(D + '/' + f, n, q, sys.argv[2:] == ['swap'])
