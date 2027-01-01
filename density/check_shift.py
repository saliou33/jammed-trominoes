"""Check a pattern of helixp.cpp exactly, without sharing its code. usage: check_shift.py W P PATTERN
The pattern gives the cells in order along whole numbers n; right = +P, down = +W. o = covered, V/H = first cell of a piece."""
import sys
from fractions import Fraction
W, P, s = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]; L = len(s); own = [0] * L
for n, ch in enumerate(s):
    if ch in 'VH':
        for k in range(3): own[(n + k * (W if ch == 'V' else P)) % L] += 1
assert all(own[n] == (s[n] != '.') for n in range(L)), 'pieces overlap or leave a covered cell without a piece'
free = [(n, d) for n in range(L) for d in (W, P) if not any(own[(n + k * d) % L] for k in range(3))]
print('covered', Fraction(sum(own), L), float(Fraction(sum(own), L)), 'of', L, 'cells;', 'JAMMED' if not free else f'NOT jammed, {len(free)} places free')
# second check on a real board: unfold it, 60 x 60 window, count free places by looking at cells only
g = [[own[(x * P + y * W) % L] for x in range(62)] for y in range(62)]
bad = sum(not (g[y][x] or g[y][x+1] or g[y][x+2]) for y in range(62) for x in range(60)) + sum(not (g[y][x] or g[y+1][x] or g[y+2][x]) for y in range(60) for x in range(62))
print('unfolded 62 x 62 window: free places', bad)
