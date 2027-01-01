#!/usr/bin/env python3
"""Checks a density certificate with whole numbers only. Standard library, shares no code with the search.
check_cert.py cert_K_G.json.gz

What is checked: for every way w to fill one row of a K-column strip after situation s (leading to situation t),
    cost(w) + pi[t] - pi[s] >= B,
where cost(w) = M * (covered share of the row) + terms that cancel, up to the border, when summed over all
places of the strip and over the packing and its quarter turn (letters read afresh in the turned copy). Summing over the rows of all strips of a big region then gives
    covered share of any jammed packing of the plane >= B / M.
Only whole numbers and a positive scale S are accepted: with NaN entries or S < 0 the comparisons would mean nothing."""
import gzip, json, sys
from fractions import Fraction
def need(ok, why):
    if not ok: sys.exit('REFUSED: ' + why)    # not assert: python -O would switch it off
z = json.load(gzip.open(sys.argv[1], 'rt')); K, G, S, a, b, phi, pi = (z[k] for k in ('K', 'G', 'S', 'a', 'b', 'phi', 'pi'))
B, M = z['bound']
need(all(type(v) is int for v in (K, G, S, a, b, B, M, *pi, *(v for p in phi for v in p))), 'every number must be a whole number')
need(S > 0 and K > G >= 1 and M == K * (K - 1) * S, 'wrong sizes or scale')
need(len(pi) == 5 ** K and len(phi) == K - G and all(len(p) == 8 ** G for p in phi), 'wrong table lengths')
# cell names: e (empty, cell above covered) f (empty, cell above empty) T U W (top, middle, bottom of a vertical piece) x y z (horizontal piece)
NAME = 'efTUWxyz'
def rows(sit):
    """All fillings of the row, given for each column 0/1/2 empty cells just above or 3/4: next one/two cells already covered."""
    todo = [('', '')]                       # (letters so far, letters that must follow)
    for c in range(K):
        new = []
        for done, must in todo:
            if sit[c] == 4: opts = 'U'
            elif sit[c] == 3: opts = 'W'
            else: opts = 'T' + 'xyz' + ('e' if sit[c] == 0 else 'f' if sit[c] == 1 else '')
            for o in opts:
                if must and o != must[0]: continue
                rest = must[1:] if must else {'x': 'yz', 'y': 'z'}.get(o, '')
                if not must and o in 'yz' and c > 0: continue    # a horizontal piece may enter only from the left border
                if o in 'ef' and len(done) >= 2 and done[-1] in 'ef' and done[-2] in 'ef': continue
                new.append((done + o, rest))
        todo = new
    return [d for d, _ in todo]             # an unfinished piece leaves through the right border
AFTER = dict(e=1, f=2, T=4, U=3, W=0, x=0, y=0, z=0)
memo = {}
def cost(w):
    if w not in memo:
        n = [NAME.index(ch) for ch in w]
        v = S * (K - 1) * sum(ch not in 'ef' for ch in w) - a * (K - 1) * (w.count('T') - w.count('x'))
        v -= b * ((K - 1) * w.count('f') - K * sum(w[i] in 'ef' and w[i + 1] in 'ef' for i in range(K - 1)))
        code = [sum(n[p + i] * 8 ** i for i in range(G)) for p in range(K - G + 1)]
        v += sum(phi[p - 1][code[0]] - phi[p - 1][code[p]] for p in range(1, K - G + 1)); memo[w] = v
    return memo[w]
low, cnt = None, 0
for s in range(5 ** K):
    sit = [s // 5 ** i % 5 for i in range(K)]
    for w in rows(sit):
        t = sum(AFTER[ch] * 5 ** i for i, ch in enumerate(w)); v = cost(w) + pi[t] - pi[s]; cnt += 1
        if low is None or v < low: low = v
print(f'{cnt} transitions, smallest value {low}'); need(low >= B, 'the bound is not reached')
print(f'OK: covered share >= {Fraction(low, M)} = {low / M:.6f}  (pieces per cell >= {low / M / 3:.6f})')
