"""Mutation tests of the AB75 Lean files. Run from the Lean project root.
Each mutant is written to R/ab75/gen/Mut.lean, compiled, and removed; the originals are not touched.
A mutant is REJECTED if the compile ends with an error; the errors must fall in the named theorem."""
import subprocess, time, os, re, sys
B = 'R/ab75/'
M = [
 ('Arithmetic', 'golay_no_split: 19 -> 3', '(4 * s1 - 4096) * 19', '(4 * s1 - 4096) * 3'),
 ('Arithmetic', 'V2_ninety: q = 90 -> 91', 'V 2 90 = 4096', 'V 2 91 = 4096'),
 ('Arithmetic', 'V3_twentythree: 23 -> 22', 'V 3 23 = 2048', 'V 3 22 = 2048'),
 ('Arithmetic', 'V2_power_of_two_set: 90 -> 89', '{0, 1, 2, 5, 90} : Finset', '{0, 1, 2, 5, 89} : Finset'),
 ('Arithmetic', 'RamanujanNagell and its check: 181 -> 180', '|x| = 181', '|x| = 180'),
 ('Arithmetic', 'V2_identity: 7 -> 8', '(2 * q + 1) ^ 2 + 7 := by', '(2 * q + 1) ^ 2 + 8 := by'),
 ('Arithmetic', 'ninety_no_split: 87 -> 1', '* 87', '* 1'),
 ('Arithmetic', 'hamming_no_split: k >= 2', '(hk : 3 \u2264 k)', '(hk : 2 \u2264 k)'),
 ('Strategies', 'chain_lemma: chain hypothesis made empty', 'F \u2286 G \u2228 G \u2286 F', 'F \u2286 G \u2228 G \u2286 G'),
 ('Strategies', 'disjoint_family_bound: 2^j -> 2^j - 1', 'weight e (mism h E) j \u2264 2 ^ j := by', 'weight e (mism h E) j \u2264 2 ^ j - 1 := by'),
 ('Strategies', 'disjoint_not_both_alive: A, B not disjoint', '(hne : A \u2260 B) (hd : Disjoint A B) : \u00ac (Alive e h A', '(hne : A \u2260 B) (hd : \u00ac Disjoint A B) : \u00ac (Alive e h A'),
 ('Strategies', 'mism: NO clause counts disjoint queries', 'p.2 = false \u2227 \u00ac Disjoint', 'p.2 = false \u2227 Disjoint'),
 ('Strategies', 'majority_correct: one output changed', 'ask Q (ask Q (leaf (some 0)) (ask', 'ask Q (ask Q (leaf none) (ask'),
 ('Strategies', 'majority_correct: two lies', 'Correct 1 majority', 'Correct 2 majority'),
]
bad = 0
for f, name, a, b in M:
    s = open(B + f + '.lean', encoding='utf-8').read()
    if a not in s:
        # the text may be split over a line end
        a2 = re.compile(r'\s+'.join(map(re.escape, a.split())))
        assert a2.search(s), name
        t = a2.sub(lambda m: b, s)
    else:
        t = s.replace(a, b)
    p = B + 'gen/Mut.lean'
    open(p, 'w', encoding='utf-8', newline='\n').write(t)
    t0 = time.time()
    r = subprocess.run(['lake', 'env', 'lean', p], capture_output=True, text=True, encoding='utf-8')
    names = []
    L = t.split('\n')
    for m in re.finditer(r'Mut\.lean:(\d+):\d+: error', r.stdout + r.stderr):
        for i in range(int(m[1]) - 1, -1, -1):
            d = re.match(r'(?:theorem|lemma|def|instance)\s*(\S*)', L[i])
            if d:
                if d[1] not in names: names.append(d[1])
                break
    ok = r.returncode != 0 and names
    bad += not ok
    print(f'{f}: {name}: {"REJECTED" if ok else "ACCEPTED"} (exit {r.returncode}, {time.time()-t0:.0f} s, errors in {", ".join(names)})', flush=True)
    os.remove(p)
print('mutants:', len(M), 'not rejected:', bad)
sys.exit(bad != 0)
