#!/usr/bin/env python3
"""check_pattern.py W WORD : lays the periodic pattern WORD (cell (r, c) has letter number c + W*r, modulo its length)
on the plane and checks, cell by cell on one full period, that pieces do not overlap, that nothing more fits, and the
exact share of covered cells. H = first cell of a horizontal piece, V = top cell of a vertical one, o = covered, . = empty."""
import sys
from fractions import Fraction
W, w = int(sys.argv[1]), sys.argv[2]; L = len(w); at = lambda r, c: w[(c + W * r) % L]
cov = [0] * L
for i in range(L):
    if w[i] == 'H': cells = [i, i + 1, i + 2]
    elif w[i] == 'V': cells = [i, i + W, i + 2 * W]
    else: continue
    # the three cells must be different cells of the plane covered once: count per residue
    for x in cells: cov[x % L] += 1
assert all(k == (w[i] != '.') for i, k in enumerate(cov)), 'overlap or wrong letter'
for i in range(L):
    assert any(cov[(i + d) % L] for d in (0, 1, 2)), f'a horizontal piece fits at {i}'
    assert any(cov[(i + d * W) % L] for d in (0, 1, 2)), f'a vertical piece fits at {i}'
print('jammed; covered share', Fraction(sum(cov), L), '=', sum(cov) / L)
for r in range(12): print(' '.join(at(r, c) for c in range(36)))
